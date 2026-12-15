//! The ML-DSA aggregate prover: native checks, digit tables, one commitment,
//! three stages, one opening, wire bytes.

use super::native::{params::K, W1Bytes, Witness};
use aerie_falcon::protocol::transcript::{ChallengeSource as _, PioTranscript as _};
use aerie_falcon::protocol::zero_extension::physical_point;
use akita_pcs::{
    AkitaCommitmentScheme, BasisMode, OpeningClaims, PolynomialGroupClaims,
    SelectedProverOpeningData,
};

use super::setup::ProverSetup;
use super::stage3::RelationTables;
use super::statement::{
    check_batch, derive_records, instance_record, records_digest, DerivedRecord, Record,
};
use super::tables::DigitTables;
use super::transcript::{
    Transcript, COMMIT_SITE, PSI_SITE, TAU_HINT_SITE, TAU_RANGE_SITE, TAU_RING_SITE,
};
use super::wire::{self, ByteBreakdown};
use super::witness::check_witnesses;
use super::{commit, stage1, stage2, stage3, weights, Config};
use crate::error::{AggregationError as Error, StatementMismatch};
use crate::substrate::OpeningField as E;

/// Prover timings and the byte breakdown of one proof. Nanosecond fields are
/// wall times of the configured Rayon pool.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProveMetrics {
    pub records: usize,
    pub padded_records: usize,
    /// Set by the caller when the setup is timed; `prove` leaves it zero.
    pub setup_ns: u128,
    /// Key expansion, target derivation and the native witness check.
    pub native_ns: u128,
    pub tables_ns: u128,
    pub commit_ns: u128,
    /// Public weights, the class tables (4.0), the recombined witness tables
    /// of stage three and the input claims.
    pub weights_ns: u128,
    pub stage1_ns: u128,
    pub stage2_ns: u128,
    pub stage3_ns: u128,
    pub pcs_prove_ns: u128,
    pub encode_ns: u128,
    pub total_ns: u128,
    pub commitment_bytes: usize,
    pub w1_bytes: usize,
    pub piop_bytes: usize,
    pub pcs_bytes: usize,
    pub proof_bytes: usize,
}

/// Prove the batch. `witnesses` come from [`super::witnesses`], which is the
/// native verification of Section 3; the prover still checks every identity
/// of Section 4 against the targets the verifier will derive, so a witness
/// that does not belong to its record is refused instead of yielding a
/// rejected proof.
pub fn prove(
    records: &[Record],
    witnesses: &[Witness],
    setup: &ProverSetup,
) -> Result<(Vec<u8>, ProveMetrics), Error> {
    prove_impl(records, witnesses, setup, |_| {}, None)
}

/// Adversarial hook: edit the digit tables after the witnesses were checked
/// and before anything is derived from the tables. The prover then runs
/// honestly on the edited tables, relation tables included.
#[cfg(test)]
pub(super) fn prove_with_table_tamper(
    records: &[Record],
    witnesses: &[Witness],
    setup: &ProverSetup,
    tamper: impl FnOnce(&mut DigitTables),
) -> Result<(Vec<u8>, ProveMetrics), Error> {
    prove_impl(records, witnesses, setup, tamper, None)
}

/// Adversarial hook: commit to the checked witnesses of `records`, then run
/// the whole protocol for another statement of the same shape, transcript
/// and work included. Fiat-Shamir is honest for the claimed statement, so
/// only the relation instances stand between this prover and acceptance.
#[cfg(test)]
pub(super) fn prove_claiming(
    records: &[Record],
    witnesses: &[Witness],
    setup: &ProverSetup,
    claimed_records: &[Record],
    claimed_w1: Vec<W1Bytes>,
) -> Result<(Vec<u8>, ProveMetrics), Error> {
    prove_impl(
        records,
        witnesses,
        setup,
        DigitTables::mark_edited,
        Some((claimed_records, claimed_w1)),
    )
}

fn prove_impl(
    records: &[Record],
    witnesses: &[Witness],
    setup: &ProverSetup,
    tamper: impl FnOnce(&mut DigitTables),
    claimed: Option<(&[Record], Vec<W1Bytes>)>,
) -> Result<(Vec<u8>, ProveMetrics), Error> {
    let total_start = std::time::Instant::now();
    let shape = setup.shape();
    check_batch(shape, records)?;
    if witnesses.len() != records.len() {
        return Err(StatementMismatch::RecordCount {
            expected: records.len(),
            actual: witnesses.len(),
        }
        .into());
    }
    let mut metrics = ProveMetrics {
        records: shape.records,
        padded_records: shape.padded,
        ..ProveMetrics::default()
    };
    let w1: Vec<_> = witnesses
        .iter()
        .map(|witness| witness.w1_bytes.clone())
        .collect();

    let derived: Vec<DerivedRecord> =
        aerie_falcon_statement::staged!("mldsa.prove.native", metrics.native_ns, {
            let derived = derive_records(records, &w1);
            check_witnesses(&derived, witnesses)?;
            derived
        });
    // Always `None` outside the adversarial test hook: from here on that
    // prover speaks for the claimed statement, not the one it checked.
    let (records, w1, derived) = match claimed {
        Some((records, w1)) => {
            let derived = derive_records(records, &w1);
            (records, w1, derived)
        }
        None => (records, w1, derived),
    };

    let (tables, polynomials) =
        aerie_falcon_statement::staged!("mldsa.prove.tables", metrics.tables_ns, {
            let mut tables = DigitTables::build(shape, witnesses)?;
            tamper(&mut tables);
            let polynomials = tables.polynomials()?;
            (tables, polynomials)
        });
    let coded = tables.coded()?;

    let instance = instance_record(shape, &records_digest(records, &w1), setup.identities());
    let mut transcript = Transcript::prover(shape, &instance)?;
    let committed = aerie_falcon_statement::staged!(
        "mldsa.prove.commit",
        metrics.commit_ns,
        commit::commit(setup, polynomials)?
    );
    metrics.commitment_bytes = committed.payload.len();
    transcript.absorb_proof(
        COMMIT_SITE,
        wire::COMMITMENT_COEFFICIENTS,
        &committed.payload,
    )?;
    let rounds = shape.rounds();
    let tau_range = transcript.challenge_extensions(TAU_RANGE_SITE, rounds)?;
    let tau_ring = transcript.challenge_extensions(TAU_RING_SITE, rounds)?;
    let psi: [E; K] = transcript
        .challenge_extensions(PSI_SITE, K)?
        .try_into()
        .expect("one challenge per row");
    // Empty for one padded record, where rho is identically one.
    let tau_hint = transcript.challenge_extensions(TAU_HINT_SITE, shape.record_vars())?;

    let (relation, claims) =
        aerie_falcon_statement::staged!("mldsa.prove.weights", metrics.weights_ns, {
            let relation =
                RelationTables::materialize(shape, &tables, &derived, &psi, &tau_ring, &tau_hint);
            let class_sums = weights::class_sums(&derived, &relation.eq);
            let claims = weights::relation_claims(&derived, &psi, &tau_ring, &class_sums);
            (relation, claims)
        });
    drop(derived);

    let (stage1_proof, first) = aerie_falcon_statement::staged!(
        "mldsa.prove.stage1",
        metrics.stage1_ns,
        stage1::prove(shape, &coded, &tau_range, &mut transcript)?
    );
    let (stage2_proof, second) = aerie_falcon_statement::staged!(
        "mldsa.prove.stage2",
        metrics.stage2_ns,
        stage2::prove(shape, &coded, &first, &mut transcript)?
    );
    let (stage3_proof, third) = aerie_falcon_statement::staged!(
        "mldsa.prove.stage3",
        metrics.stage3_ns,
        stage3::prove(
            shape,
            &coded,
            relation,
            &claims,
            psi,
            &second,
            &mut transcript
        )?
    );
    drop(coded);
    drop(tables);

    let session = transcript.pcs_session()?;
    let work = transcript.finish()?;
    let pcs = aerie_falcon_statement::staged!("mldsa.prove.pcs", metrics.pcs_prove_ns, {
        let claims = PolynomialGroupClaims::new(
            physical_point(&third.point, shape.cells()),
            third.openings.clone(),
            committed.group,
        )?;
        let claims = OpeningClaims::from_groups(vec![claims])?;
        let catalog = Config::catalog()?;
        let opening = SelectedProverOpeningData::from_committed_claims::<Config>(
            claims,
            vec![committed.handle],
            catalog,
        )?;
        AkitaCommitmentScheme::<Config>::new(catalog.clone()).batched_prove(
            &setup.prover,
            opening,
            &setup.backend,
            &session,
            BasisMode::Lagrange,
        )?
    });

    let breakdown = ByteBreakdown::of(shape, work.len(), pcs.len());
    let bytes = aerie_falcon_statement::staged!("mldsa.prove.encode", metrics.encode_ns, {
        wire::encode(&wire::Proof {
            shape,
            w1,
            commitment: committed.payload,
            stage1: stage1_proof,
            stage2: stage2_proof,
            stage3: stage3_proof,
            work,
            pcs,
        })
    });
    debug_assert_eq!(bytes.len(), breakdown.total);
    metrics.w1_bytes = breakdown.w1;
    metrics.piop_bytes = breakdown.piop;
    metrics.pcs_bytes = breakdown.pcs;
    metrics.proof_bytes = bytes.len();
    metrics.total_ns = total_start.elapsed().as_nanos();
    Ok((bytes, metrics))
}
