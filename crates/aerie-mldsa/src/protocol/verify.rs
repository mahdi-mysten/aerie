//! The ML-DSA aggregate verifier: native targets per record, the three
//! stages replayed, the terminal of Section 4, one Akita opening.

use super::native::params::K;
use aerie_falcon::protocol::transcript::{ChallengeSource as _, PioTranscript as _};
use aerie_falcon::protocol::zero_extension::physical_point;
use akita_params::BasisMode;
use akita_types::{CommittedGroup, GroupBatchStatement, OpeningClaims, PolynomialGroupClaims};
use akita_verifier::SetupPolicy;

use super::setup::VerifierSetup;
use super::stage3::RelationTerminal;
use super::statement::{check_batch, derive_records, instance_record, records_digest, Record};
use super::transcript::{
    Transcript, COMMIT_SITE, PSI_SITE, TAU_HINT_SITE, TAU_RANGE_SITE, TAU_RING_SITE,
};
use super::wire::{self, ByteBreakdown};
use super::{stage1, stage2, stage3, weights, COEFFICIENT_VARS};
use aerie_falcon::error::{
    AggregationError as Error, MalformedProof, RejectionStage, UnsupportedBatch,
};
use aerie_falcon::protocol::algebra::{eq_evaluation, eq_table};
use aerie_falcon::substrate::OpeningField as E;

/// Verifier timings and the byte breakdown of the checked proof.
#[derive(Clone, Copy, Debug, Default)]
pub struct VerifyMetrics {
    pub records: usize,
    pub padded_records: usize,
    /// Key expansion, hashing and the targets `T` of every record.
    pub target_derivation_ns: u128,
    /// Stage replay, including the public evaluations at `tau_ring` and `r3`.
    pub stage_verify_ns: u128,
    pub pcs_verify_ns: u128,
    pub total_ns: u128,
    pub w1_bytes: usize,
    pub piop_bytes: usize,
    pub pcs_bytes: usize,
    pub proof_bytes: usize,
}

/// Verify `proof` for `records` under `setup`. Everything the verifier
/// compares against comes from the records, the proof's `w1` blocks and the
/// catalog; the setup contributes only the public matrix.
pub fn verify(
    records: &[Record],
    proof: &[u8],
    setup: &VerifierSetup,
) -> Result<VerifyMetrics, Error> {
    let total_start = std::time::Instant::now();
    let decoded = wire::decode(proof)?;
    let shape = decoded.shape;
    check_batch(shape, records)?;
    if shape != setup.shape() {
        return Err(UnsupportedBatch::SetupSize {
            expected: setup.records(),
            actual: shape.records,
        }
        .into());
    }
    let breakdown = ByteBreakdown::of(shape, decoded.work.len(), decoded.pcs.len());
    let mut metrics = VerifyMetrics {
        records: shape.records,
        padded_records: shape.padded,
        w1_bytes: breakdown.w1,
        piop_bytes: breakdown.piop,
        pcs_bytes: breakdown.pcs,
        proof_bytes: proof.len(),
        ..VerifyMetrics::default()
    };

    let derived = aerie_falcon_statement::staged!(
        "mldsa.verify.targets",
        metrics.target_derivation_ns,
        derive_records(records, &decoded.w1)
    );

    let instance = instance_record(
        shape,
        &records_digest(records, &decoded.w1),
        setup.identities(),
    );
    let mut transcript = Transcript::verifier(shape, &instance, &decoded.work)?;
    transcript.absorb_proof(
        COMMIT_SITE,
        wire::COMMITMENT_COEFFICIENTS,
        &decoded.commitment,
    )?;
    let rounds = shape.rounds();
    let (third, session) =
        aerie_falcon_statement::staged!("mldsa.verify.stages", metrics.stage_verify_ns, {
            let tau_range = transcript.challenge_extensions(TAU_RANGE_SITE, rounds)?;
            let tau_ring = transcript.challenge_extensions(TAU_RING_SITE, rounds)?;
            let psi: [E; K] = transcript
                .challenge_extensions(PSI_SITE, K)?
                .try_into()
                .expect("one challenge per row");
            let tau_hint = transcript.challenge_extensions(TAU_HINT_SITE, shape.record_vars())?;
            let first = stage1::verify(shape, &tau_range, &decoded.stage1, &mut transcript)?;
            let second = stage2::verify(shape, &first, &decoded.stage2, &mut transcript)?;
            // The three sums per kappa of Section 4 are O(cells) over the
            // materialized eq(tau_ring, x) and, at the end, eq(r3, x).
            let eq_ring = eq_table(&tau_ring);
            let class_sums = weights::class_sums(&derived, &eq_ring);
            let claims = weights::relation_claims(&derived, &psi, &tau_ring, &class_sums);
            let third = stage3::verify(
                shape,
                &second,
                &claims,
                &decoded.stage3,
                &mut transcript,
                |point| {
                    let eq_at = eq_evaluation(&tau_ring, point);
                    let (etilde, etilde_top) =
                        weights::class_sums_at(&derived, &eq_ring, &eq_table(point));
                    let rho = eq_evaluation(&tau_hint, &point[COEFFICIENT_VARS..]);
                    RelationTerminal {
                        weights: weights::weights_at(&derived, &psi, &tau_ring, point),
                        eq: eq_at,
                        rho,
                        rho_sigma: rho * stage3::slack_selector_at(point),
                        class: weights::class_evaluations(eq_at, &etilde, &etilde_top),
                        psi,
                    }
                },
            )?;
            let session = transcript.pcs_session()?;
            // Every planned event ran and no nonce is left over.
            transcript.finish()?;
            (third, session)
        });
    drop(derived);

    aerie_falcon_statement::staged!("mldsa.verify.pcs", metrics.pcs_verify_ns, {
        let commitment = wire::parse_commitment(&decoded.commitment)?;
        let group = CommittedGroup::new(*setup.profile(), commitment)
            .map_err(|_| Error::MalformedProof(MalformedProof::CommitmentShape))?;
        let point = physical_point(&third.point, shape.cells());
        let claims = PolynomialGroupClaims::new(point.as_slice(), third.openings, &group)
            .map_err(|_| Error::MalformedProof(MalformedProof::CommitmentShape))?;
        let claims = OpeningClaims::from_groups(vec![claims])
            .map_err(|_| Error::MalformedProof(MalformedProof::CommitmentShape))?;
        let statement = GroupBatchStatement::new(setup.selection(), claims)
            .map_err(|_| Error::MalformedProof(MalformedProof::CommitmentShape))?;
        setup
            .akita
            .batched_verify(
                &decoded.pcs,
                &session,
                statement,
                BasisMode::Lagrange,
                SetupPolicy::Check(None),
            )
            .map_err(|_| Error::ProofRejected {
                stage: RejectionStage::PcsOpening,
            })?;
    });
    metrics.total_ns = total_start.elapsed().as_nanos();
    Ok(metrics)
}
