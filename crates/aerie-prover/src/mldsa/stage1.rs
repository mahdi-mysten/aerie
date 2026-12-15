//! Stage one: `basis16_product` for every digit table (Section 4).
//!
//! One [`ProductGroup`] folds every source at once, so the compact lookup
//! and source scan are shared, exactly as the Falcon driver shares them
//! between `a1` and `a2`. No instance is inactive: every table lives on the
//! shared domain.

use aerie_falcon::protocol::stage::evaluate_compressed;
use aerie_falcon::protocol::transcript::PioTranscript;
use akita_algebra::{gruen_split_eq, GruenSplitEqPolynomial};
use jolt_field::{One as _, Zero as _};

pub(super) use super::shared::internals::stage1::{flat_claims, Stage1Output, Stage1Proof};
use super::transcript::{append_round, STAGE1};
use super::{Shape, SOURCE_COUNT};
use crate::error::AggregationError as Error;
use crate::protocol::kernels::product_kernel::ProductGroup;
use crate::protocol::source_tables::CodedSource;
use crate::substrate::OpeningField as E;

pub(super) fn prove<T: PioTranscript>(
    shape: Shape,
    sources: &[CodedSource<'_>],
    tau_range: &[E],
    transcript: &mut T,
) -> Result<(Stage1Proof, Stage1Output), Error> {
    let rounds = shape.rounds();
    if sources.len() != SOURCE_COUNT || tau_range.len() != rounds {
        return Err(Error::internal("stage-one inputs do not match the shape"));
    }
    let gammas = transcript.challenge_extensions(&STAGE1.gamma_site(), SOURCE_COUNT)?;
    let mut group = ProductGroup::new(sources.iter().collect(), gammas, rounds)?;
    let mut equality = gruen_split_eq(tau_range, None)?;
    // Every instance sums to zero on an honest table.
    let mut claim = E::zero();
    let mut messages = Vec::with_capacity(rounds);
    let mut point = Vec::with_capacity(rounds);
    for round in 0..rounds {
        let (first, second) = (equality.e_in_current(), equality.e_out_current());
        let [q1, q2] = group.round_coefficients(first, second)?;
        let message = eq_factored_message(&equality, claim, q1, q2);
        let challenge = append_round(transcript, STAGE1, round, &message)?;
        claim = evaluate_compressed(message, claim, challenge);
        group.bind(challenge)?;
        equality
            .round_mut()
            .expect("active equality round")
            .bind(challenge);
        messages.push(message);
        point.push(challenge);
    }
    let leaves = group.terminal_leaves()?;
    let claims: Vec<[E; 2]> = leaves.as_chunks::<2>().0.to_vec();
    transcript.absorb_extensions(&STAGE1.terminal_site(), &flat_claims(&claims))?;
    Ok((
        Stage1Proof {
            rounds: messages,
            claims: claims.clone(),
        },
        Stage1Output { point, claims },
    ))
}

/// The compressed cubic `ell(X) Q(X)` from the kernel's `q_1, q_2`: the
/// current claim fixes `Q(0)`, and the running equality scalar multiplies
/// everything the kernel did not weight.
pub(super) fn eq_factored_message(
    equality: &GruenSplitEqPolynomial<E>,
    claim: E,
    q1: E,
    q2: E,
) -> [E; 3] {
    let tau = equality
        .round()
        .expect("active equality round")
        .coordinate();
    let scale = equality.current_scalar();
    let q0_scaled = claim - scale * tau * (q1 + q2);
    let ell_constant = E::one() - tau;
    let ell_linear = tau + tau - E::one();
    [
        ell_constant * q0_scaled,
        scale * (ell_constant * q2 + ell_linear * q1),
        scale * ell_linear * q2,
    ]
}
