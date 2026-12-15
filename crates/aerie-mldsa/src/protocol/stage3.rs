//! Stage three, verifier side: one `range_source_link` instance per digit
//! table and the `l + k + 2` relation instances (4.1)-(4.4), in one
//! degree-three sumcheck (Section 4). The verifier batches the input
//! claims, replays the rounds and compares the final claim with the
//! terminal recomputed from the opened digits and the public weights. The
//! prover's half is `aerie-prover`'s `mldsa/stage3.rs`.

use super::native::{
    digits::{Family, SOURCE_COUNT},
    params::{K, L, Q},
};
use aerie_falcon::error::{AggregationError as Error, MalformedProof, RejectionStage};
use aerie_falcon::protocol::algebra::eq_evaluation;
use aerie_falcon::protocol::transcript::PioTranscript;
use aerie_falcon::substrate::OpeningField as E;
use jolt_field::{One as _, Ring as _, Zero as _};

use super::stage2::Stage2Output;
use super::transcript::{verify_stage, STAGE3};
use super::weights::ClassProducts;
use super::{Shape, COEFFICIENT_VARS};

/// Stage-three wire data: the cubic rounds and the 160 opened values
/// `Z_s(r3)` the Akita opening authenticates.
#[derive(Clone, Debug, PartialEq)]
pub struct Stage3Proof {
    pub rounds: Vec<[E; 3]>,
    pub openings: Vec<E>,
}

/// The opening point `r3` and the values opened there.
#[derive(Clone, Debug, PartialEq)]
pub struct Stage3Output {
    pub point: Vec<E>,
    pub openings: Vec<E>,
}

/// The relation instances after the 160 links, in `gamma^(3)` order:
/// `ring_relation`, `z_link_m` for `m < 5`, `ab_link_kappa` for `kappa < 6`,
/// `hint_count`. Each `m` and each `kappa` is its own instance so that no two
/// rows can cancel.
pub const RELATION_COUNT: usize = 1 + L + K + 1;

/// Instances in `gamma^(3)` order: the 160 links, then the relations.
pub const GAMMA_COUNT: usize = SOURCE_COUNT + RELATION_COUNT;

/// `delta_0(r) = eq(0^8, r_coef)`, the multilinear extension of the
/// coefficient-cell-0 indicator at a stage-three point.
#[must_use]
pub fn slack_selector_at(point: &[E]) -> E {
    point[..COEFFICIENT_VARS]
        .iter()
        .fold(E::one(), |product, &r| product * (E::one() - r))
}

/// The input claims of (4.1), (4.3) and (4.4), the right-hand sides the
/// verifier computes from the public data; (4.2) sums to zero.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RelationClaims {
    pub ring: E,
    pub ab: [E; K],
    pub hint: E,
}

/// The relation batching coefficients in `gamma^(3)` order.
pub struct RelationGammas {
    pub ring: E,
    pub z: [E; L],
    pub ab: [E; K],
    pub hint: E,
}

impl RelationGammas {
    /// Split the stage challenges into the link coefficients and the
    /// relation coefficients.
    #[must_use]
    pub fn split(gammas: &[E]) -> (&[E], Self) {
        debug_assert_eq!(gammas.len(), GAMMA_COUNT);
        let (links, relations) = gammas.split_at(SOURCE_COUNT);
        let gammas = Self {
            ring: relations[0],
            z: core::array::from_fn(|m| relations[1 + m]),
            ab: core::array::from_fn(|kappa| relations[1 + L + kappa]),
            hint: relations[1 + L + K],
        };
        (links, gammas)
    }

    /// The batched input claim of the relation instances.
    #[must_use]
    pub fn input_claim(&self, claims: &RelationClaims) -> E {
        let ab = self
            .ab
            .iter()
            .zip(&claims.ab)
            .fold(E::zero(), |sum, (&gamma, &claim)| sum + gamma * claim);
        self.ring * claims.ring + ab + self.hint * claims.hint
    }
}

/// The witness-side values at one point: the family recombinations (3.1)
/// with their offsets, and the two `Sigma` digits raw.
pub struct Values {
    pub z: [E; L],
    pub zbar: [E; L],
    pub a: [E; K],
    pub b: [E; K],
    pub s: [E; K],
    pub v: [E; K],
    /// `d_0, d_1`; the `Sigma` value is `16 d_1 + d_0 + 136`, and (4.4)
    /// carries the `136` on its right-hand side.
    pub d: [E; 2],
}

/// `sum_d 16^d Z_{s + d}(r) + C` for every ring element of `family`.
#[must_use]
pub fn family_values<const M: usize>(openings: &[E], family: Family) -> [E; M] {
    debug_assert_eq!(family.polys(), M);
    let sixteen = E::from_i64(16);
    let offset = E::from_i64(i64::from(family.offset()));
    core::array::from_fn(|poly| {
        let first = family.first_source() + poly * family.digits();
        openings[first..first + family.digits()]
            .iter()
            .rev()
            .fold(E::zero(), |acc, &digit| acc * sixteen + digit)
            + offset
    })
}

/// The witness values at `r3` from the 160 opened digits, by the affine
/// recombination (3.1) of every family with its own offset `C`.
#[must_use]
pub fn recombine(openings: &[E]) -> Values {
    debug_assert_eq!(openings.len(), SOURCE_COUNT);
    let sigma = Family::Sigma.first_source();
    Values {
        z: family_values(openings, Family::Z),
        zbar: family_values(openings, Family::Zbar),
        a: family_values(openings, Family::A),
        b: family_values(openings, Family::B),
        s: family_values(openings, Family::S),
        v: family_values(openings, Family::V),
        d: [openings[sigma], openings[sigma + 1]],
    }
}

/// The public evaluations at `r3` the verifier computes: `W_m(r3)`,
/// `eq(tau_ring, r3)`, `rho(r3)`, `rho(r3) delta_0(r3)`, the four products
/// (4.0) per `kappa`, and the batching vector `psi`.
pub struct RelationTerminal {
    pub weights: [E; L],
    pub eq: E,
    pub rho: E,
    /// `rho(r3) delta_0(r3_coef)`, the factor of the slack digits in (4.4).
    pub rho_sigma: E,
    pub class: [ClassProducts<E>; K],
    pub psi: [E; K],
}

/// The relation part of the final claim of Section 4, term by term.
#[must_use]
pub fn relation_terminal(gammas: &RelationGammas, values: &Values, public: &RelationTerminal) -> E {
    let q = E::from_i64(i64::from(Q));
    let sixteen = E::from_i64(16);
    let sum = |terms: &mut dyn Iterator<Item = E>| terms.fold(E::zero(), |sum, term| sum + term);

    // gamma_ring [ sum_m W_m z_m - eq sum_kappa psi_kappa (a_kappa + q v_kappa)
    //              - sum_kappa psi_kappa (Lambda1_kappa s_kappa + Lambda2_kappa s_kappa^2) ]
    let products = sum(&mut public
        .weights
        .iter()
        .zip(&values.z)
        .map(|(&weight, &z)| weight * z));
    let lifted = sum(&mut public
        .psi
        .iter()
        .zip(&values.a)
        .zip(&values.v)
        .map(|((&psi, &a), &v)| psi * (a + q * v)));
    let classes = sum(&mut public
        .psi
        .iter()
        .zip(&public.class)
        .zip(&values.s)
        .map(|((&psi, class), &s)| psi * (class.lambda1 * s + class.lambda2 * s * s)));
    let ring = gammas.ring * (products - public.eq * lifted - classes);

    // sum_m gamma_{z,m} eq (z_m + zbar_m)
    let z_links = sum(&mut gammas
        .z
        .iter()
        .zip(&values.z)
        .zip(&values.zbar)
        .map(|((&gamma, &z), &zbar)| gamma * public.eq * (z + zbar)));

    // sum_kappa gamma_{ab,kappa} [ eq (a_kappa + b_kappa) - Delta1_kappa s_kappa - Delta2_kappa s_kappa^2 ]
    let ab_links = sum(&mut gammas
        .ab
        .iter()
        .zip(&public.class)
        .zip(values.a.iter().zip(&values.b).zip(&values.s))
        .map(|((&gamma, class), ((&a, &b), &s))| {
            gamma * (public.eq * (a + b) - class.delta1 * s - class.delta2 * s * s)
        }));

    // gamma_hint [ rho sum_kappa s_kappa^2 + rho delta_0 (16 d_1 + d_0) ]
    let weight = sum(&mut values.s.iter().map(|&s| s * s));
    let slack = sixteen * values.d[1] + values.d[0];
    let hint = gammas.hint * (public.rho * weight + public.rho_sigma * slack);

    ring + z_links + ab_links + hint
}

/// The expected final claim of Section 4: the 160 links on the opened
/// digits, then the relations on their recombination.
#[must_use]
pub fn terminal(
    gammas: &[E],
    stage2_point: &[E],
    point: &[E],
    openings: &[E],
    public: &RelationTerminal,
) -> E {
    let (link_gammas, relation_gammas) = RelationGammas::split(gammas);
    let equality = eq_evaluation(stage2_point, point);
    let links = openings
        .iter()
        .zip(link_gammas)
        .fold(E::zero(), |sum, (&value, &gamma)| {
            sum + gamma * equality * value * (value + E::one())
        });
    links + relation_terminal(&relation_gammas, &recombine(openings), public)
}

pub fn verify<T: PioTranscript>(
    shape: Shape,
    stage2: &Stage2Output,
    claims: &RelationClaims,
    proof: &Stage3Proof,
    transcript: &mut T,
    public_at: impl FnOnce(&[E]) -> RelationTerminal,
) -> Result<Stage3Output, Error> {
    let rounds = shape.rounds();
    if proof.rounds.len() != rounds || proof.openings.len() != SOURCE_COUNT {
        return Err(MalformedProof::StageShape.into());
    }
    let gammas = transcript.challenge_extensions(&STAGE3.gamma_site(), GAMMA_COUNT)?;
    let (link_gammas, relation_gammas) = RelationGammas::split(&gammas);
    let claim = stage2
        .images
        .iter()
        .zip(link_gammas)
        .fold(E::zero(), |sum, (&image, &gamma)| sum + gamma * image)
        + relation_gammas.input_claim(claims);
    let (point, final_claim) = verify_stage(&proof.rounds, rounds, claim, transcript, STAGE3)?;
    transcript.absorb_extensions(&STAGE3.terminal_site(), &proof.openings)?;
    let public = public_at(&point);
    if final_claim != terminal(&gammas, &stage2.point, &point, &proof.openings, &public) {
        return Err(Error::ProofRejected {
            stage: RejectionStage::Stage3,
        });
    }
    Ok(Stage3Output {
        point,
        openings: proof.openings.clone(),
    })
}
