//! Stage two, verifier side: `range_leaf` for the two stage-one child
//! claims of every digit table (Section 4), under the normalized
//! shared-equality recurrence of `falcon.md` Section 10.3: the equality
//! point is `r1`, the round message is `(q_1, .., q_4)` and the terminal
//! compares the claim with the batched quartics of the opened range images,
//! with no further equality factor. The prover's half is `aerie-prover`'s
//! `mldsa/stage2.rs`.

use aerie_falcon::error::{AggregationError as Error, MalformedProof, RejectionStage};
use aerie_falcon::protocol::relations::quartic::QuarticPolynomial;
use aerie_falcon::protocol::stage2::range_leaf::advance;
use aerie_falcon::protocol::transcript::PioTranscript;
use aerie_falcon::substrate::OpeningField as E;
use jolt_field::Zero as _;

use super::stage1::Stage1Output;
use super::transcript::{append_round, STAGE2};
use super::{Shape, SOURCE_COUNT};

/// Stage-two wire data: the quartic rounds and the 160 folded range images
/// `P_s(r2)`.
#[derive(Clone, Debug, PartialEq)]
pub struct Stage2Proof {
    pub rounds: Vec<[E; 4]>,
    pub images: Vec<E>,
}

/// What stage three consumes: the point `r2` and the range images.
#[derive(Clone, Debug, PartialEq)]
pub struct Stage2Output {
    pub point: Vec<E>,
    pub images: Vec<E>,
}

pub const GAMMA_COUNT: usize = 2 * SOURCE_COUNT;

/// The batched input claim: `gamma_{2s}` weights the low child, `gamma_{2s+1}`
/// the high child of source `s`.
#[must_use]
pub fn input_claim(gammas: &[E], claims: &[[E; 2]]) -> E {
    claims
        .iter()
        .flatten()
        .zip(gammas)
        .fold(E::zero(), |sum, (&claim, &gamma)| sum + gamma * claim)
}

#[must_use]
pub fn terminal_claim(gammas: &[E], images: &[E]) -> E {
    images
        .iter()
        .zip(gammas.as_chunks::<2>().0)
        .fold(E::zero(), |sum, (&image, gamma)| {
            sum + gamma[0] * QuarticPolynomial::Low.evaluate(image)
                + gamma[1] * QuarticPolynomial::High.evaluate(image)
        })
}

pub fn verify<T: PioTranscript>(
    shape: Shape,
    stage1: &Stage1Output,
    proof: &Stage2Proof,
    transcript: &mut T,
) -> Result<Stage2Output, Error> {
    let rounds = shape.rounds();
    if proof.rounds.len() != rounds || proof.images.len() != SOURCE_COUNT {
        return Err(MalformedProof::StageShape.into());
    }
    let gammas = transcript.challenge_extensions(&STAGE2.gamma_site(), GAMMA_COUNT)?;
    let mut claim = input_claim(&gammas, &stage1.claims);
    let mut point = Vec::with_capacity(rounds);
    for (round, (&message, &alpha)) in proof.rounds.iter().zip(&stage1.point).enumerate() {
        let challenge = append_round(transcript, STAGE2, round, &message)?;
        claim = advance(claim, alpha, message, challenge);
        point.push(challenge);
    }
    if terminal_claim(&gammas, &proof.images) != claim {
        return Err(Error::ProofRejected {
            stage: RejectionStage::Stage2,
        });
    }
    transcript.absorb_extensions(&STAGE2.terminal_site(), &proof.images)?;
    Ok(Stage2Output {
        point,
        images: proof.images.clone(),
    })
}
