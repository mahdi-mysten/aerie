//! Stage one, verifier side: `basis16_product` for every digit table
//! (Section 4). The prover's half is `aerie-prover`'s `mldsa/stage1.rs`.

use aerie_falcon::error::{AggregationError as Error, MalformedProof, RejectionStage};
use aerie_falcon::protocol::algebra::eq_evaluation;
use aerie_falcon::protocol::transcript::PioTranscript;
use aerie_falcon::substrate::OpeningField as E;
use jolt_field::Zero as _;

use super::transcript::{verify_stage, STAGE1};
use super::{Shape, SOURCE_COUNT};

/// Stage-one wire data: the compressed cubic rounds and the 160 child claim
/// pairs `(A_s^lo(r1), A_s^hi(r1))`.
#[derive(Clone, Debug, PartialEq)]
pub struct Stage1Proof {
    pub rounds: Vec<[E; 3]>,
    pub claims: Vec<[E; 2]>,
}

/// What stage two consumes: the point `r1` and the child claims.
#[derive(Clone, Debug, PartialEq)]
pub struct Stage1Output {
    pub point: Vec<E>,
    pub claims: Vec<[E; 2]>,
}

/// The 320 terminal values in transcript order: low then high per source.
#[must_use]
pub fn flat_claims(claims: &[[E; 2]]) -> Vec<E> {
    claims.iter().flatten().copied().collect()
}

pub fn verify<T: PioTranscript>(
    shape: Shape,
    tau_range: &[E],
    proof: &Stage1Proof,
    transcript: &mut T,
) -> Result<Stage1Output, Error> {
    let rounds = shape.rounds();
    if proof.claims.len() != SOURCE_COUNT || proof.rounds.len() != rounds {
        return Err(MalformedProof::StageShape.into());
    }
    let gammas = transcript.challenge_extensions(&STAGE1.gamma_site(), SOURCE_COUNT)?;
    let (point, final_claim) = verify_stage(&proof.rounds, rounds, E::zero(), transcript, STAGE1)?;
    transcript.absorb_extensions(&STAGE1.terminal_site(), &flat_claims(&proof.claims))?;
    let equality = eq_evaluation(tau_range, &point);
    let expected = proof
        .claims
        .iter()
        .zip(&gammas)
        .fold(E::zero(), |sum, (&[low, high], &gamma)| {
            sum + gamma * equality * low * high
        });
    if final_claim != expected {
        return Err(Error::ProofRejected {
            stage: RejectionStage::Stage1,
        });
    }
    Ok(Stage1Output {
        point,
        claims: proof.claims.clone(),
    })
}
