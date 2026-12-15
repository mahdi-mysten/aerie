//! Offline regeneration of the ML-DSA fold-schedule catalog
//! (`specs/mldsa.md` Section 7).
//!
//! The `aerie_fp64_signed_width4_mldsa` family shares the width-4 planner
//! policy and holds one single-group row `(nv, polys)` per parameter set and
//! padded record count, `polys = 114` for ML-DSA-44 and `166` for ML-DSA-65,
//! `nv = 13..=16`: every committed ML-DSA digit table lives in one Akita
//! group opened at one point, so the family has no grouped rows and no
//! scalar producers. Rows are planned by the same `akita_planner::find_schedule`
//! path, and rendered and published through the same renderer and
//! transactional publisher, as the Falcon catalogs in
//! `schedule_catalog_regen.rs`. The Falcon artifacts are never read or
//! written here.
//!
//! Regenerate with the catalog feature OFF:
//!
//! ```text
//! cargo test -p aerie-pcs-config --release --no-default-features \
//!     --test mldsa_catalog_regen -- --ignored --nocapture
//! ```
//!
//! Each planned row prints the planner's proof-payload and setup estimates
//! on stderr.

use aerie_pcs_config::configs::Fp64SignedWidth4Mldsa;
use akita_config::{policy_of, CommitmentConfig, TrustedScheduleCatalog, ValidatedScheduleCatalog};
use akita_error::AkitaError;
use akita_params::{
    ChunkedWitnessCfg, CommittedGroupBatchProfile, FoldSchedule, FoldScheduleEstimate,
    PolynomialGroupLayout, ScheduleLookupKey,
};
use akita_planner::emit::{
    publish_artifact_outputs, render_schedule_artifact_outputs_with_validation,
    MaterializationDiagnostics, MaterializedEntry, PlannerCost, PreplannedSchedule,
};
use akita_planner::{find_schedule, EmitSpec};
use std::path::{Path, PathBuf};
use std::time::Instant;

const MLDSA_FAMILY: &str = "aerie_fp64_signed_width4_mldsa";
/// One group carries every committed width-4 digit table of a batch.
/// ML-DSA-44: 20 `Z`, 20 `Zbar`, 20 `A`, 20 `B`, 4 `S`, 28 `V`, 2 `Sigma`.
/// ML-DSA-65: 25 `Z`, 25 `Zbar`, 30 `A`, 30 `B`, 6 `S`, 48 `V`, 2 `Sigma`.
const MLDSA_GROUP_POLYS: [usize; 2] = [114, 166];
/// Padded record counts `N* <= 32` (the `2^13` PCS floor) through `N* = 256`,
/// the protocol's record cap.
const MIN_NUM_VARS: usize = 13;
const MAX_NUM_VARS: usize = 16;

fn requested_keys() -> Vec<PolynomialGroupLayout> {
    MLDSA_GROUP_POLYS
        .into_iter()
        .flat_map(|polys| {
            (MIN_NUM_VARS..=MAX_NUM_VARS)
                .map(move |num_vars| PolynomialGroupLayout::new(num_vars, polys))
        })
        .collect()
}

fn output_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("src")
        .join("schedules")
}

fn artifact_path() -> PathBuf {
    output_dir().join(format!("{MLDSA_FAMILY}.aks"))
}

fn estimate_json(estimate: &FoldScheduleEstimate) -> serde_json::Value {
    serde_json::json!({
        "estimated_proof_payload_bytes": estimate.estimated_proof_payload_bytes().expect("proof byte estimate"),
        "estimated_num_setup_field_elements": estimate.estimated_num_setup_field_elements,
    })
}

/// Reprice a planned schedule with Akita's own byte and setup sizing rules.
fn expanded_estimate_json<Cfg: CommitmentConfig>(
    key: &ScheduleLookupKey,
    schedule: &FoldSchedule,
) -> serde_json::Value {
    serde_json::json!({
        "estimated_proof_payload_bytes": akita_schedules::expanded_schedule_proof_estimate_bytes(
            key, schedule, &policy_of::<Cfg>(ChunkedWitnessCfg::default_non_chunked()),
        ).expect("expanded proof estimate"),
        "estimated_num_setup_field_elements": akita_params::setup_matrix_capacity_for_schedule(schedule)
            .expect("expanded setup capacity").num_field_elements,
    })
}

/// Pure DP regeneration of one row, as the Falcon harness plans its scalar
/// rows. The planner's sizing is checked against Akita's expanded schedule
/// pricing and printed: these estimates are the PCS share of the ML-DSA
/// proof that the benchmark rows are compared against.
fn regen<Cfg: CommitmentConfig>(key: PolynomialGroupLayout) -> Result<FoldSchedule, AkitaError> {
    let lookup = ScheduleLookupKey::single(key);
    let started = Instant::now();
    let planned = find_schedule(
        &lookup,
        Cfg::committed_source_contract()?,
        &[],
        &policy_of::<Cfg>(ChunkedWitnessCfg::default_non_chunked()),
        Cfg::ring_challenge_config,
    )?;
    planned.schedule.validate_structure()?;
    assert_eq!(
        estimate_json(&planned.estimate),
        expanded_estimate_json::<Cfg>(&lookup, &planned.schedule),
        "planner estimate must match expanded schedule sizing for {} {lookup:?}",
        Cfg::schedule_family_name(),
    );
    eprintln!(
        "planned {} scalar (nv={}, polys={}): estimated proof payload {} B, setup {} field elements, {} fold levels in {:.2?}",
        Cfg::schedule_family_name(),
        key.num_vars(),
        key.num_polynomials(),
        planned.estimate.estimated_proof_payload_bytes()?,
        planned.estimate.estimated_num_setup_field_elements,
        planned.schedule.num_fold_levels(),
        started.elapsed(),
    );
    Ok(planned.schedule)
}

/// Every row is planned here and handed to the renderer as a preplanned
/// schedule, which it audits against the policy on emission. The family has
/// no grouped rows: the protocol opens one group at one point.
fn mldsa_spec(output_dir: &Path) -> EmitSpec {
    let keys = requested_keys();
    let preplanned = keys
        .iter()
        .map(|&key| PreplannedSchedule {
            key: ScheduleLookupKey::single(key),
            schedule: regen::<Fp64SignedWidth4Mldsa>(key).expect("plan the ML-DSA row"),
            planner_cost: PlannerCost::default(),
        })
        .collect();
    EmitSpec {
        family_name: MLDSA_FAMILY,
        policy: policy_of::<Fp64SignedWidth4Mldsa>(ChunkedWitnessCfg::default_non_chunked()),
        source_contract: Fp64SignedWidth4Mldsa::committed_source_contract()
            .expect("mldsa source contract"),
        keys,
        grouped_requests: Vec::new(),
        preplanned,
        output_path: output_dir.join(format!("{MLDSA_FAMILY}.aks")),
        ring_challenge_config: <Fp64SignedWidth4Mldsa as CommitmentConfig>::ring_challenge_config,
    }
}

/// The renderer silently drops a row whose search reports
/// `UnsupportedSchedule`. Every ML-DSA shape must have a row, so a missing
/// one fails the run before anything is written.
fn every_requested_row_planned(
    spec: &EmitSpec,
    entries: &[MaterializedEntry],
) -> Result<(), String> {
    let planned: Vec<ScheduleLookupKey> = entries.iter().map(MaterializedEntry::key).collect();
    for key in &spec.keys {
        let key = ScheduleLookupKey::single(*key);
        if !planned.contains(&key) {
            return Err(format!(
                "{}: no schedule planned for {key:?}",
                spec.family_name
            ));
        }
    }
    if planned.len() != spec.keys.len() {
        return Err(format!(
            "{}: {} rows planned for {} requested keys",
            spec.family_name,
            planned.len(),
            spec.keys.len()
        ));
    }
    Ok(())
}

fn rows_of(
    catalog: &TrustedScheduleCatalog<Fp64SignedWidth4Mldsa>,
) -> Vec<(CommittedGroupBatchProfile, FoldSchedule)> {
    catalog
        .rows()
        .map(|row| (row.profiles().clone(), row.schedule().clone()))
        .collect()
}

/// Bind the artifact on disk to the preset exactly as the runtime does.
fn checked_in_catalog() -> (TrustedScheduleCatalog<Fp64SignedWidth4Mldsa>, Vec<u8>) {
    let path = artifact_path();
    let artifact = std::fs::read(&path)
        .unwrap_or_else(|error| panic!("read mldsa artifact {}: {error}", path.display()));
    let catalog = TrustedScheduleCatalog::from_artifact_bytes(
        &artifact,
        ChunkedWitnessCfg::default_non_chunked(),
    )
    .expect("bind the checked-in mldsa catalog to its preset");
    (catalog, artifact)
}

/// The trusted-catalog checks the Falcon harness runs on its artifacts
/// (`retained_catalog_matches_emitted_shapes`): the artifact holds exactly
/// the requested keys, once each; every row is one width-4 group with a
/// single base-16 digit and no precommitted producers; and re-auditing and
/// re-encoding the rows reproduces the checked-in bytes.
fn assert_catalog_is_canonical(
    catalog: &TrustedScheduleCatalog<Fp64SignedWidth4Mldsa>,
    artifact: &[u8],
) {
    assert_eq!(catalog.family_name(), MLDSA_FAMILY);
    let keys: Vec<ScheduleLookupKey> = requested_keys()
        .into_iter()
        .map(ScheduleLookupKey::single)
        .collect();
    for key in &keys {
        catalog.resolve_key(key).unwrap_or_else(|error| {
            panic!("{MLDSA_FAMILY}: requested key {key:?} has no checked-in row: {error}")
        });
    }
    assert_eq!(
        keys.len(),
        catalog.len(),
        "{MLDSA_FAMILY}: catalog contains unrequested rows"
    );
    for (row_index, row) in catalog.rows().enumerate() {
        let profiles = row.profiles();
        assert!(
            profiles.precommitteds.is_empty(),
            "{MLDSA_FAMILY} row {row_index}: single-group rows have no producers"
        );
        let digits = profiles.final_group.inner.digits;
        assert_eq!(
            digits.log_basis, 4,
            "{MLDSA_FAMILY} row {row_index}: width-4 group must use inner basis 2^4"
        );
        assert_eq!(
            digits.num_digits, 1,
            "{MLDSA_FAMILY} row {row_index}: width-4 group must use one inner digit"
        );
    }
    let audited = ValidatedScheduleCatalog::try_new(
        MLDSA_FAMILY,
        rows_of(catalog),
        &policy_of::<Fp64SignedWidth4Mldsa>(ChunkedWitnessCfg::default_non_chunked()),
        Fp64SignedWidth4Mldsa::ring_challenge_config,
    )
    .expect("audit every retained schedule");
    assert_eq!(
        audited.to_artifact_bytes().expect("encode audited rows"),
        artifact,
        "{MLDSA_FAMILY}: re-encoded rows differ from the checked-in artifact"
    );
}

/// Coverage check without the offline DP, as the Falcon harness runs on its
/// own artifacts: a stale or hand-edited ML-DSA artifact fails here.
#[test]
fn retained_mldsa_catalog_matches_emitted_shapes() {
    // `regenerate` names its family by this literal.
    assert_eq!(Fp64SignedWidth4Mldsa::schedule_family_name(), MLDSA_FAMILY);
    let (catalog, artifact) = checked_in_catalog();
    assert_catalog_is_canonical(&catalog, &artifact);
}

#[test]
#[ignore = "offline DP regeneration; rewrites src/schedules/aerie_fp64_signed_width4_mldsa.aks"]
fn regenerate() {
    let specs = [mldsa_spec(&output_dir())];
    let outputs = render_schedule_artifact_outputs_with_validation(
        &specs,
        MaterializationDiagnostics {
            row_progress: true,
            ..Default::default()
        },
        every_requested_row_planned,
    )
    .expect("render generated outputs");
    for dest in publish_artifact_outputs(outputs).expect("publish generated outputs") {
        println!("wrote {}", dest.display());
    }
    let (catalog, artifact) = checked_in_catalog();
    assert_catalog_is_canonical(&catalog, &artifact);
}

/// Akita derives its own work plan from the schedule and the opening layout
/// and binds it into its instance descriptor. The root batch of the
/// evaluation claims is therefore priced at the real table count of each
/// set, not at Falcon's nine: `m` over `|K|` for `m` claims at one point,
/// 7 work bits for 114 tables and 8 for 166
/// (`specs/mldsa-ledger.md` Section 3).
#[test]
fn akita_prices_the_root_evaluation_batch_at_the_table_count() {
    use akita_config::derive_transcript_grinding_plan;
    use akita_params::{GrindingSite, OpeningClaimsLayout};

    let (catalog, _) = checked_in_catalog();
    for key in requested_keys() {
        let polys = key.num_polynomials();
        let row = catalog
            .resolve_key(&ScheduleLookupKey::single(key))
            .expect("checked-in row");
        let layout = OpeningClaimsLayout::from_groups(vec![key]).expect("one-group layout");
        let plan =
            derive_transcript_grinding_plan::<Fp64SignedWidth4Mldsa>(row.schedule(), &layout, None)
                .expect("native work plan");
        let root: Vec<_> = plan
            .runs()
            .iter()
            .filter(|run| matches!(run.site(), GrindingSite::EvaluationBatch { level: 0 }))
            .collect();
        assert_eq!(root.len(), 1, "{key:?}: one root batch");
        assert_eq!(root[0].multiplicity(), 1, "{key:?}");
        assert_eq!(root[0].loss_factor(), polys as u64, "{key:?}");
        let expected_bits = match polys {
            114 => 7,
            166 => 8,
            other => panic!("unexpected table count {other}"),
        };
        assert_eq!(root[0].grind_bits(), expected_bits, "{key:?}");
        println!(
            "{key:?}: {} runs, {} nonce bits, at most {} nonce bytes",
            plan.runs().len(),
            plan.total_nonce_bits(),
            plan.nonce_max_bytes()
        );
    }
}
