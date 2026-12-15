//! Stage two: `range_leaf` for the two stage-one child claims of every digit table (Section 4).
//!
//! One [`QuarticGroup`] carries both quartic leaves of every source with
//! their own `gamma^(2)`, under the normalized shared-equality recurrence of
//! `falcon.md` Section 10.3: the equality point is `r1`, the round message
//! is `(q_1, .., q_4)` and the terminal compares the claim with the batched
//! quartics of the opened range images, with no further equality factor.

use aerie_falcon::protocol::relations::quartic::QuarticPolynomial;
use aerie_falcon::protocol::stage2::range_leaf::advance;
use aerie_falcon::protocol::transcript::PioTranscript;
use akita_algebra::gruen_split_eq;

use super::shared::internals::stage2::{input_claim, terminal_claim, GAMMA_COUNT};
pub(super) use super::shared::internals::stage2::{Stage2Output, Stage2Proof};
use super::stage1::Stage1Output;
use super::transcript::{append_round, STAGE2};
use super::{Shape, SOURCE_COUNT};
use crate::error::AggregationError as Error;
use crate::protocol::kernels::quartic_kernel::{QuarticGroup, QuarticSource, WeightedQuartic};
use crate::protocol::source_tables::CodedSource;

pub(super) fn prove<T: PioTranscript>(
    shape: Shape,
    sources: &[CodedSource<'_>],
    stage1: &Stage1Output,
    transcript: &mut T,
) -> Result<(Stage2Proof, Stage2Output), Error> {
    let rounds = shape.rounds();
    if sources.len() != SOURCE_COUNT
        || stage1.point.len() != rounds
        || stage1.claims.len() != SOURCE_COUNT
    {
        return Err(Error::internal("stage-two inputs do not match the shape"));
    }
    let gammas = transcript.challenge_extensions(&STAGE2.gamma_site(), GAMMA_COUNT)?;
    let mut claim = input_claim(&gammas, &stage1.claims);
    let quartic_sources = sources
        .iter()
        .zip(gammas.as_chunks::<2>().0)
        .map(|(source, gamma)| {
            QuarticSource::new(
                source,
                vec![
                    WeightedQuartic {
                        polynomial: QuarticPolynomial::Low,
                        weight: gamma[0],
                    },
                    WeightedQuartic {
                        polynomial: QuarticPolynomial::High,
                        weight: gamma[1],
                    },
                ],
            )
        })
        .collect();
    let mut group = QuarticGroup::new(quartic_sources, rounds)?;
    let mut equality = gruen_split_eq(&stage1.point, None)?;
    let mut messages = Vec::with_capacity(rounds);
    let mut point = Vec::with_capacity(rounds);
    for round in 0..rounds {
        let (first, second) = (equality.e_in_current(), equality.e_out_current());
        let message = group.round_coefficients(first, second)?;
        let challenge = append_round(transcript, STAGE2, round, &message)?;
        claim = advance(claim, stage1.point[round], message, challenge);
        group.bind(challenge)?;
        equality
            .round_mut()
            .expect("active equality round")
            .bind(challenge);
        messages.push(message);
        point.push(challenge);
    }
    let images = group.terminal_images()?.to_vec();
    if terminal_claim(&gammas, &images) != claim {
        return Err(Error::internal("range leaf terminal equation failed"));
    }
    transcript.absorb_extensions(&STAGE2.terminal_site(), &images)?;
    Ok((
        Stage2Proof {
            rounds: messages,
            images: images.clone(),
        },
        Stage2Output { point, images },
    ))
}
