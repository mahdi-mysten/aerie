//! Stage three: one `range_source_link` instance per digit table and the
//! `l + k + 2` relation instances (4.1)-(4.4), in one degree-three sumcheck (Section 4).
//!
//! The source links run the compact [`QuadraticGroup`] prefix of the Falcon
//! driver for three rounds, then continue on the handed-off dense lanes with
//! the same split equality. The relations fold their own tables in the
//! opening field, every table a summand needs, and take the constant,
//! quadratic and cubic coefficients of their round polynomial from pair sums
//! of products of at most three linear factors; the cubic comes only from
//! the `s^2` terms. One compressed cubic per round carries links and
//! relations together, and the running claim recovers the linear
//! coefficient, so a relation whose Boolean sum differs from its public
//! input claim cannot be made to match the opened digits at the end.

use super::native::{
    digits::{Family, SOURCE_COUNT},
    params::{K, L, N, Q},
};
use aerie_falcon::protocol::stage::evaluate_compressed;
use aerie_falcon::protocol::transcript::PioTranscript;
use akita_algebra::{gruen_split_eq, GruenSplitEqPolynomial};
use jolt_field::{One as _, Ring as _, Zero as _};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

#[cfg(test)]
use super::shared::internals::stage3::{relation_terminal, terminal, RelationTerminal, Values};
pub(super) use super::shared::internals::stage3::{RelationClaims, Stage3Output, Stage3Proof};
use super::shared::internals::stage3::{RelationGammas, GAMMA_COUNT};
use super::stage2::Stage2Output;
use super::statement::DerivedRecord;
use super::tables::DigitTables;
use super::transcript::{append_round, STAGE3};
use super::weights::{class_tables, public_weights, ClassProducts};
use super::Shape;
use crate::error::AggregationError as Error;
use crate::protocol::algebra::{eq_table, fold, pair_sums};
use crate::protocol::kernels::fold_rows_in_place;
use crate::protocol::kernels::range_source_kernel::{QuadraticGroup, QuadraticSource};
use crate::protocol::source_tables::CodedSource;
use crate::substrate::OpeningField as E;

/// The prover's tables of the relation instances on the shared domain, all
/// in the opening field so one fold serves every round. The witness tables
/// are the affine recombinations (3.1) of the committed digits, so an edited
/// digit changes them too and the prover runs honestly on what it committed.
pub(super) struct RelationTables {
    /// `W_m` of (5.1).
    pub weights: [Vec<E>; L],
    pub z: [Vec<E>; L],
    pub zbar: [Vec<E>; L],
    pub a: [Vec<E>; K],
    pub b: [Vec<E>; K],
    pub s: [Vec<E>; K],
    pub v: [Vec<E>; K],
    /// `eq(tau_ring, x)`.
    pub eq: Vec<E>,
    /// `rho(x) = eq(tau_hint, i(x))`, constant over a record's coefficients.
    pub rho: Vec<E>,
    /// `rho(x) delta_0(x)`: `rho` at coefficient cell 0 of every record and
    /// zero at its other 255 coefficients, the selector through which (4.4)
    /// reads the slack digits. Without it the sum over a record's cells
    /// would read all 256 cells of each `Sigma` table, and in-alphabet
    /// digits at the other cells could pay for any hint weight.
    pub rho_sigma: Vec<E>,
    /// The products (4.0) of every `kappa`.
    pub class: [ClassProducts<Vec<E>>; K],
    /// The two `Sigma` digit tables `d_0, d_1`, raw as (4.4) reads them.
    pub sigma: [Vec<E>; 2],
    /// Whether the digit tables still hold the checked witnesses.
    #[cfg(test)]
    pub honest: bool,
}

impl RelationTables {
    /// Materialize every table from the committed digits, the derived
    /// records and the challenges.
    pub(super) fn materialize(
        shape: Shape,
        digits: &DigitTables,
        derived: &[DerivedRecord],
        psi: &[E; K],
        tau_ring: &[E],
        tau_hint: &[E],
    ) -> Self {
        let eq = eq_table(tau_ring);
        let class = class_tables(shape, derived, &eq);
        let weights = public_weights(shape, derived, psi, tau_ring);
        let rho = record_eq_table(shape, tau_hint);
        let rho_sigma = slack_selector(&rho);
        let sigma = Family::Sigma.first_source();
        Self {
            weights,
            z: family_array(digits.family_values(Family::Z)),
            zbar: family_array(digits.family_values(Family::Zbar)),
            a: family_array(digits.family_values(Family::A)),
            b: family_array(digits.family_values(Family::B)),
            s: family_array(digits.family_values(Family::S)),
            v: family_array(digits.family_values(Family::V)),
            eq,
            rho,
            rho_sigma,
            class,
            sigma: [digits.lifted(sigma), digits.lifted(sigma + 1)],
            #[cfg(test)]
            honest: digits.is_honest(),
        }
    }
}

/// `rho(x) = eq(tau_hint, i(x))` over the shared domain; for `d_sig = 0`
/// the table is identically one.
fn record_eq_table(shape: Shape, tau_hint: &[E]) -> Vec<E> {
    debug_assert_eq!(tau_hint.len(), shape.record_vars());
    let rows = eq_table(tau_hint);
    let mut rho = Vec::with_capacity(shape.cells());
    for &row in &rows {
        rho.extend(core::iter::repeat_n(row, N));
    }
    rho
}

/// `rho(x) delta_0(x)` over the shared domain, with `delta_0(x) = [j(x) = 0]`
/// the indicator of coefficient cell 0.
fn slack_selector(rho: &[E]) -> Vec<E> {
    rho.iter()
        .enumerate()
        .map(|(cell, &rho)| if cell % N == 0 { rho } else { E::zero() })
        .collect()
}

fn family_array<const M: usize>(tables: Vec<Vec<E>>) -> [Vec<E>; M] {
    tables.try_into().unwrap_or_else(|tables: Vec<Vec<E>>| {
        panic!("expected {M} ring elements, got {}", tables.len())
    })
}

/// The relations' running state. Their message needs no claim: the sent
/// coefficients come straight from the tables.
struct RelationProver {
    tables: RelationTables,
    gammas: RelationGammas,
    psi: [E; K],
}

impl RelationProver {
    /// `(c_0, c_2, c_3)` of the batched relation round polynomial. On one
    /// pair every table is a line `t_0 + t_1 X`; a product of two lines has
    /// `c_0 = t_0 u_0`, `c_2 = t_1 u_1`, and a line times the square
    /// `s_0^2 + 2 s_0 s_1 X + s_1^2 X^2` has `c_0 = t_0 s_0^2`,
    /// `c_2 = t_0 s_1^2 + 2 t_1 s_0 s_1`, `c_3 = t_1 s_1^2`. The linear
    /// coefficient is recovered from the claim and never computed.
    fn message(&self) -> [E; 3] {
        let tables = &self.tables;
        let gammas = &self.gammas;
        let psi = &self.psi;
        let half = tables.eq.len() / 2;
        let q = E::from_i64(i64::from(Q));
        let sixteen = E::from_i64(16);
        pair_sums::<3, _>(half, |pair| {
            let low = 2 * pair;
            let high = low + 1;
            let line = |table: &[E]| (table[low], table[high] - table[low]);
            let (eq0, eq1) = line(&tables.eq);
            let mut c0 = E::zero();
            let mut c2 = E::zero();
            let mut c3 = E::zero();

            // ring_relation (4.1) before its gamma: sum_m W_m z_m, and the
            // z_link_m (4.2) alongside, eq (z_m + zbar_m).
            let mut ring0 = E::zero();
            let mut ring2 = E::zero();
            let mut ring3 = E::zero();
            for (((weight, z), zbar), &gamma_z) in tables
                .weights
                .iter()
                .zip(&tables.z)
                .zip(&tables.zbar)
                .zip(&gammas.z)
            {
                let (w0, w1) = line(weight);
                let (z0, z1) = line(z);
                ring0 += w0 * z0;
                ring2 += w1 * z1;
                let (zbar0, zbar1) = line(zbar);
                c0 += gamma_z * eq0 * (z0 + zbar0);
                c2 += gamma_z * eq1 * (z1 + zbar1);
            }

            // Y = sum_kappa psi_kappa (a_kappa + q v_kappa) as a line, and the
            // hint weight sum_kappa s_kappa(X)^2 = h0 + h1 X + h2 X^2.
            let mut y0 = E::zero();
            let mut y1 = E::zero();
            let mut h0 = E::zero();
            let mut h1 = E::zero();
            let mut h2 = E::zero();
            for (kappa, &psi) in psi.iter().enumerate() {
                let (a0, a1) = line(&tables.a[kappa]);
                let (b0, b1) = line(&tables.b[kappa]);
                let (s0, s1) = line(&tables.s[kappa]);
                let (v0, v1) = line(&tables.v[kappa]);
                let class = &tables.class[kappa];
                let (lambda1_0, lambda1_1) = line(&class.lambda1);
                let (lambda2_0, lambda2_1) = line(&class.lambda2);
                let (delta1_0, delta1_1) = line(&class.delta1);
                let (delta2_0, delta2_1) = line(&class.delta2);
                let ss0 = s0 * s0;
                let ss1 = s1 * s1;
                let s01 = s0 * s1;
                let s01_twice = s01 + s01;

                y0 += psi * (a0 + q * v0);
                y1 += psi * (a1 + q * v1);
                // - psi_kappa (Lambda1_kappa s_kappa + Lambda2_kappa s_kappa^2)
                ring0 -= psi * (lambda1_0 * s0 + lambda2_0 * ss0);
                ring2 -= psi * (lambda1_1 * s1 + lambda2_0 * ss1 + lambda2_1 * s01_twice);
                ring3 -= psi * (lambda2_1 * ss1);

                // ab_link_kappa (4.3): eq (a + b) - Delta1 s - Delta2 s^2.
                let gamma_ab = gammas.ab[kappa];
                c0 += gamma_ab * (eq0 * (a0 + b0) - delta1_0 * s0 - delta2_0 * ss0);
                c2 += gamma_ab
                    * (eq1 * (a1 + b1) - delta1_1 * s1 - delta2_0 * ss1 - delta2_1 * s01_twice);
                c3 -= gamma_ab * (delta2_1 * ss1);

                h0 += ss0;
                h1 += s01_twice;
                h2 += ss1;
            }
            // - eq Y
            ring0 -= eq0 * y0;
            ring2 -= eq1 * y1;
            c0 += gammas.ring * ring0;
            c2 += gammas.ring * ring2;
            c3 += gammas.ring * ring3;

            // hint_count (4.4): rho sum_kappa s_kappa^2 + rho delta_0 (16 d_1 + d_0),
            // the weight against rho and the slack line against the selector.
            let (d0_0, d0_1) = line(&tables.sigma[0]);
            let (d1_0, d1_1) = line(&tables.sigma[1]);
            let slack0 = sixteen * d1_0 + d0_0;
            let slack1 = sixteen * d1_1 + d0_1;
            let (rho0, rho1) = line(&tables.rho);
            let (selector0, selector1) = line(&tables.rho_sigma);
            c0 += gammas.hint * (rho0 * h0 + selector0 * slack0);
            c2 += gammas.hint * (rho0 * h2 + rho1 * h1 + selector1 * slack1);
            c3 += gammas.hint * (rho1 * h2);

            [c0, c2, c3]
        })
    }

    /// Bind the round variable in every table.
    fn bind(&mut self, challenge: E) {
        let tables = &mut self.tables;
        let mut all: Vec<&mut Vec<E>> = Vec::with_capacity(2 * L + 4 * K + 4 * K + 5);
        all.extend(tables.weights.iter_mut());
        all.extend(tables.z.iter_mut());
        all.extend(tables.zbar.iter_mut());
        all.extend(tables.a.iter_mut());
        all.extend(tables.b.iter_mut());
        all.extend(tables.s.iter_mut());
        all.extend(tables.v.iter_mut());
        all.push(&mut tables.eq);
        all.push(&mut tables.rho);
        all.push(&mut tables.rho_sigma);
        for class in &mut tables.class {
            all.extend([
                &mut class.lambda1,
                &mut class.lambda2,
                &mut class.delta1,
                &mut class.delta2,
            ]);
        }
        all.extend(tables.sigma.iter_mut());
        #[cfg(feature = "parallel")]
        all.into_par_iter().for_each(|table| fold(table, challenge));
        #[cfg(not(feature = "parallel"))]
        for table in all {
            fold(table, challenge);
        }
    }

    /// The witness values once every table is one cell.
    #[cfg(test)]
    fn values(&self) -> Values {
        let tables = &self.tables;
        Values {
            z: core::array::from_fn(|m| tables.z[m][0]),
            zbar: core::array::from_fn(|m| tables.zbar[m][0]),
            a: core::array::from_fn(|kappa| tables.a[kappa][0]),
            b: core::array::from_fn(|kappa| tables.b[kappa][0]),
            s: core::array::from_fn(|kappa| tables.s[kappa][0]),
            v: core::array::from_fn(|kappa| tables.v[kappa][0]),
            d: [tables.sigma[0][0], tables.sigma[1][0]],
        }
    }

    /// The public values once every table is one cell.
    #[cfg(test)]
    fn public(&self) -> RelationTerminal {
        let tables = &self.tables;
        RelationTerminal {
            weights: core::array::from_fn(|m| tables.weights[m][0]),
            eq: tables.eq[0],
            rho: tables.rho[0],
            rho_sigma: tables.rho_sigma[0],
            class: core::array::from_fn(|kappa| ClassProducts {
                lambda1: tables.class[kappa].lambda1[0],
                lambda2: tables.class[kappa].lambda2[0],
                delta1: tables.class[kappa].delta1[0],
                delta2: tables.class[kappa].delta2[0],
            }),
            psi: self.psi,
        }
    }
}

/// The compressed cubic of one source-link round from the pair sums
/// `(q_1, q_2)` the kernels produce, as the Falcon driver reconstructs it.
fn link_message(equality: &GruenSplitEqPolynomial<E>, claim: E, linear: E, quadratic: E) -> [E; 3] {
    super::stage1::eq_factored_message(equality, claim, linear, quadratic)
}

/// Pair sums of the dense link rounds: `sum_s gamma_s delta_s (2 left_s + 1)`
/// and `sum_s gamma_s delta_s^2`, each weighted by the split equality of the
/// pair, matching the kernel's own first dense contraction.
fn dense_link_coefficients(table: &[E], gammas: &[E], first: &[E], second: &[E]) -> [E; 2] {
    let lanes = gammas.len();
    let pairs = table.len() / (2 * lanes);
    debug_assert_eq!(first.len() * second.len(), pairs);
    let first_mask = first.len() - 1;
    let first_bits = first.len().trailing_zeros();
    pair_sums::<2, _>(pairs, |pair| {
        let weight = first[pair & first_mask] * second[pair >> first_bits];
        let left = &table[(2 * pair) * lanes..(2 * pair + 1) * lanes];
        let right = &table[(2 * pair + 1) * lanes..(2 * pair + 2) * lanes];
        let mut linear = E::zero();
        let mut quadratic = E::zero();
        for ((&left, &right), &gamma) in left.iter().zip(right).zip(gammas) {
            let delta = right - left;
            let weighted = gamma * delta;
            linear += weighted * (left + left + E::one());
            quadratic += weighted * delta;
        }
        [weight * linear, weight * quadratic]
    })
}

pub(super) fn prove<T: PioTranscript>(
    shape: Shape,
    sources: &[CodedSource<'_>],
    relation: RelationTables,
    claims: &RelationClaims,
    psi: [E; K],
    stage2: &Stage2Output,
    transcript: &mut T,
) -> Result<(Stage3Proof, Stage3Output), Error> {
    let rounds = shape.rounds();
    if sources.len() != SOURCE_COUNT
        || stage2.point.len() != rounds
        || stage2.images.len() != SOURCE_COUNT
        || relation.eq.len() != shape.cells()
    {
        return Err(Error::internal("stage-three inputs do not match the shape"));
    }
    // The compact prefix is exactly three rounds; the shared domain always
    // has more, so the dense lanes always exist.
    if rounds <= 3 {
        return Err(Error::internal("stage three needs more than three rounds"));
    }
    let gammas = transcript.challenge_extensions(&STAGE3.gamma_site(), GAMMA_COUNT)?;
    let (link_gammas, relation_gammas) = RelationGammas::split(&gammas);
    let link_sources = sources
        .iter()
        .zip(link_gammas)
        .map(|(source, &gamma)| QuadraticSource::new(source, gamma))
        .collect();
    let mut compact = Some(QuadraticGroup::new(link_sources, rounds)?);
    let mut dense: Option<Vec<E>> = None;
    let mut pending: Option<[E; 2]> = None;
    let mut equality = gruen_split_eq(&stage2.point, None)?;
    let mut link_claim = stage2
        .images
        .iter()
        .zip(link_gammas)
        .fold(E::zero(), |sum, (&image, &gamma)| sum + gamma * image);
    let mut claim = link_claim + relation_gammas.input_claim(claims);
    let mut relation = RelationProver {
        tables: relation,
        gammas: relation_gammas,
        psi,
    };
    let mut messages = Vec::with_capacity(rounds);
    let mut point = Vec::with_capacity(rounds);
    for round in 0..rounds {
        let [linear, quadratic] = if let Some(group) = compact.as_mut() {
            let (first, second) = (equality.e_in_current(), equality.e_out_current());
            group.round_coefficients(first, second)?
        } else if let Some(coefficients) = pending.take() {
            coefficients
        } else {
            let (first, second) = (equality.e_in_current(), equality.e_out_current());
            let table = dense.as_deref().expect("dense lanes follow the prefix");
            dense_link_coefficients(table, link_gammas, first, second)
        };
        let link = link_message(&equality, link_claim, linear, quadratic);
        let relation_message = relation.message();
        let message = [
            link[0] + relation_message[0],
            link[1] + relation_message[1],
            link[2] + relation_message[2],
        ];
        let challenge = append_round(transcript, STAGE3, round, &message)?;
        claim = evaluate_compressed(message, claim, challenge);
        link_claim = evaluate_compressed(link, link_claim, challenge);
        equality
            .round_mut()
            .expect("active equality round")
            .bind(challenge);
        if let Some(group) = compact.as_mut() {
            // The third bind materializes the lanes and, in the same pass,
            // contracts the next round against the equality it will use.
            let next = (group.rounds_completed() == 2)
                .then(|| (equality.e_in_current(), equality.e_out_current()));
            pending = group.bind_compact(challenge, next)?;
            if !group.is_compact_prefix() {
                let group = compact.take().expect("the prefix is live");
                dense = Some(group.into_dense_sources()?);
            }
        } else {
            let table = dense.as_mut().expect("dense lanes follow the prefix");
            fold_rows_in_place(table, SOURCE_COUNT, challenge, "mldsa-link");
        }
        relation.bind(challenge);
        messages.push(message);
        point.push(challenge);
    }
    let openings = dense.expect("every round folded the dense lanes");
    if openings.len() != SOURCE_COUNT {
        return Err(Error::internal("stage three did not fold to one row"));
    }
    #[cfg(test)]
    {
        // The verifier's terminal on the opened digits must equal the
        // prover's folded tables: the recombination (3.1) commutes with
        // folding, and the terminal formula is the prover's summand at the
        // final point. This holds for edited tables too.
        let public = relation.public();
        let from_openings = terminal(&gammas, &stage2.point, &point, &openings, &public);
        let from_tables =
            link_claim + relation_terminal(&relation.gammas, &relation.values(), &public);
        assert_eq!(from_openings, from_tables);
        // On an honest batch the claim recovered round by round from the
        // messages is that value too. An edited digit breaks a public input
        // claim instead, which is exactly what the verifier must catch.
        if relation.tables.honest {
            assert_eq!(claim, from_tables);
        }
    }
    transcript.absorb_extensions(&STAGE3.terminal_site(), &openings)?;
    Ok((
        Stage3Proof {
            rounds: messages,
            openings: openings.clone(),
        },
        Stage3Output { point, openings },
    ))
}
