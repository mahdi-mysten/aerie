//! The protocol and public-table rows of `specs/mldsa.md` Section 9, on
//! honest records from the Mysten wrapper.

use super::native::{
    digits::Family,
    indicators,
    params::{C_TILDE_BYTES, GAMMA2, K, N, OMEGA_I32, W1_PAIR_BITS, W1_VALUES, W1_WIRE_BYTES, Z_B},
    signer::{extreme_quotient_record, honest_records},
    PublicKeyBytes, SignatureBytes, W1Bytes, Witness,
};
use super::prove::{prove_claiming, prove_with_table_tamper};
use super::statement::derive_records;
use super::tables::DigitTables;
use super::weights::{
    class_evaluations, class_sums, class_sums_at, class_tables, lambda_values,
    negacyclic_eq_transform, public_weights, weights_at,
};
use super::wire::HEADER_BYTES;
use super::*;
use crate::error::{AggregationError as Error, MalformedProof, RejectionStage};
use crate::protocol::algebra::{eq_evaluation, eq_table, evaluate_mle, sample_point};
use crate::substrate::OpeningField as E;
use aerie_falcon::protocol::transcript::TestTranscript;
use jolt_field::{Field as _, One as _, Ring as _, Zero as _};

fn fixture(count: usize, seed: u64) -> (Vec<Record>, Vec<SignatureBytes>) {
    honest_records(count, seed)
        .into_iter()
        .map(|(public_key, message, signature)| {
            (
                Record::new(PublicKeyBytes::from(public_key), message),
                SignatureBytes::parse(&signature).expect("honest signature"),
            )
        })
        .unzip()
}

/// The same records naming their keys through a [`SignerSet`].
fn set_records(records: &[Record]) -> (SignerSet, Vec<Record>) {
    let keys: Vec<PublicKeyBytes> = records
        .iter()
        .map(|record| record.public_key().clone())
        .collect();
    let set = SignerSet::new(&keys);
    let records = records
        .iter()
        .enumerate()
        .map(|(index, record)| {
            set.record(index, record.message().to_vec())
                .expect("signer in the set")
        })
        .collect();
    (set, records)
}

struct RoundTrip {
    records: Vec<Record>,
    witnesses: Vec<Witness>,
    setup: ProverSetup,
    verifier: VerifierSetup,
    proof: Vec<u8>,
    prove_metrics: ProveMetrics,
    verify_metrics: VerifyMetrics,
}

fn round_trip(count: usize, seed: u64) -> RoundTrip {
    let (records, signatures) = fixture(count, seed);
    let witnesses = witnesses(&records, &signatures).expect("honest witnesses");
    let setup = ProverSetup::new(count).expect("prover setup");
    let verifier = setup.verifier().expect("derived verifier");
    let (proof, prove_metrics) = prove(&records, &witnesses, &setup).expect("proof");
    let verify_metrics = verify(&records, &proof, &verifier).expect("verifies");
    assert_eq!(prove_metrics.records, count);
    assert_eq!(verify_metrics.records, count);
    assert_eq!(prove_metrics.proof_bytes, proof.len());
    assert_eq!(
        prove_metrics.w1_bytes + prove_metrics.piop_bytes + prove_metrics.pcs_bytes,
        proof.len()
    );
    assert_eq!(verify_metrics.proof_bytes, proof.len());
    eprintln!(
        "mldsa N={count} N*={}: prove {:.1} ms (native {:.1}, tables {:.1}, commit {:.1}, \
         weights {:.1}, s1 {:.1}, s2 {:.1}, s3 {:.1}, pcs {:.1}); verify {:.1} ms (targets \
         {:.1}, stages {:.1}, pcs {:.1}); bytes w1 {} piop {} pcs {} total {}",
        prove_metrics.padded_records,
        ms(prove_metrics.total_ns),
        ms(prove_metrics.native_ns),
        ms(prove_metrics.tables_ns),
        ms(prove_metrics.commit_ns),
        ms(prove_metrics.weights_ns),
        ms(prove_metrics.stage1_ns),
        ms(prove_metrics.stage2_ns),
        ms(prove_metrics.stage3_ns),
        ms(prove_metrics.pcs_prove_ns),
        ms(verify_metrics.total_ns),
        ms(verify_metrics.target_derivation_ns),
        ms(verify_metrics.stage_verify_ns),
        ms(verify_metrics.pcs_verify_ns),
        prove_metrics.w1_bytes,
        prove_metrics.piop_bytes,
        prove_metrics.pcs_bytes,
        prove_metrics.proof_bytes,
    );
    RoundTrip {
        records,
        witnesses,
        setup,
        verifier,
        proof,
        prove_metrics,
        verify_metrics,
    }
}

fn ms(ns: u128) -> f64 {
    ns as f64 / 1e6
}

fn rejected(result: Result<VerifyMetrics, Error>) -> RejectionStage {
    match result {
        Err(Error::ProofRejected { stage }) => stage,
        other => panic!("expected a rejection, got {other:?}"),
    }
}

/// Write `value` into the digit tables of ring element `poly` of `family`
/// at `cell` through the family's own encoding, so every digit stays in the
/// alphabet and only the relation instances can refuse the edit.
fn write_value(tables: &mut DigitTables, family: Family, poly: usize, cell: usize, value: i32) {
    let first = family.first_source() + poly * family.digits();
    for (digit, &d) in family.encode(value).iter().enumerate() {
        tables.table_mut(first + digit)[cell] = d;
    }
}

/// A proof of `records` from the honest witnesses with `edit` applied to the
/// committed digit tables.
fn tampered(
    records: &[Record],
    witnesses: &[Witness],
    setup: &ProverSetup,
    edit: impl FnOnce(&mut DigitTables),
) -> Vec<u8> {
    prove_with_table_tamper(records, witnesses, setup, edit)
        .expect("the prover runs on the edited tables")
        .0
}

/// (4.4) reads each record's slack from its coefficient cell 0 alone, which
/// is what bounds the hint weight by `omega - sigma` with `sigma` in
/// `[0, 255]`: a slack raised at cell 0 is refused on its own and when a
/// `Sigma` digit at another coefficient of the same record is lowered to
/// restore the record's digit sum. The other 255 cells of the two `Sigma`
/// tables are range-checked and carry no part of the statement.
#[test]
fn hint_slack_is_read_from_coefficient_cell_zero_only() {
    let (records, signatures) = fixture(2, 0x6d6c_1007);
    let witnesses = witnesses(&records, &signatures).expect("honest witnesses");
    let setup = ProverSetup::new(2).expect("prover setup");
    let verifier = setup.verifier().expect("verifier");
    let d0 = Family::Sigma.first_source();
    let sigma = witnesses[1].sigma;
    assert!((0..255).contains(&sigma));
    // Record 1: its coefficient cell 0 and one other coefficient.
    let slack_cell = N;
    let other_cell = N + 7;

    for slack in [sigma + 1, 255] {
        let proof = tampered(&records, &witnesses, &setup, |tables| {
            write_value(tables, Family::Sigma, 0, slack_cell, slack);
        });
        assert_eq!(
            rejected(verify(&records, &proof, &verifier)),
            RejectionStage::Stage3,
            "slack {slack}"
        );
    }
    let proof = tampered(&records, &witnesses, &setup, |tables| {
        write_value(tables, Family::Sigma, 0, slack_cell, sigma + 1);
        tables.table_mut(d0)[other_cell] = -1;
    });
    assert_eq!(
        rejected(verify(&records, &proof, &verifier)),
        RejectionStage::Stage3,
        "slack raised at cell 0 and paid for at cell 7"
    );
    let proof = tampered(&records, &witnesses, &setup, |tables| {
        tables.table_mut(d0)[other_cell] = -1;
        tables.table_mut(d0 + 1)[other_cell + 1] = 7;
    });
    verify(&records, &proof, &verifier).expect("the other cells carry no part of the statement");
}

/// A class digit outside `{-1, 0, 1}` is refused whatever in-window `a`, `b`
/// accompany it: `D(s) < 0` there, two nonnegative window values never sum
/// to it, and (4.3) lifts to the integers, so a pair summing to
/// `D(s) + 2^20` does not pass either.
#[test]
fn class_outside_the_classes_rejects_for_every_a_b() {
    let (records, signatures) = fixture(1, 0x6d6c_1008);
    let witnesses = witnesses(&records, &signatures).expect("honest witness");
    let setup = ProverSetup::new(1).expect("prover setup");
    let verifier = setup.verifier().expect("verifier");
    let (kappa, j) = (2, 11);
    let index = kappa * N + j;
    let indicators = indicators(&witnesses[0].w1_bytes)[index];
    let honest = (witnesses[0].a[index], witnesses[0].b[index]);
    let top = Family::A.upper();
    for s in [2, -2, 7, -8] {
        let length = indicators.length(s);
        assert!(length < 0, "D({s}) = {length}");
        let mut pairs = vec![honest, (0, 0), (top, top)];
        let wrapped = length + (1 << 20);
        if (0..=2 * top).contains(&wrapped) {
            pairs.push((wrapped.min(top), wrapped - wrapped.min(top)));
        }
        for (a, b) in pairs {
            let proof = tampered(&records, &witnesses, &setup, |tables| {
                write_value(tables, Family::S, kappa, j, s);
                write_value(tables, Family::A, kappa, j, a);
                write_value(tables, Family::B, kappa, j, b);
            });
            assert_eq!(
                rejected(verify(&records, &proof, &verifier)),
                RejectionStage::Stage3,
                "s = {s}, a = {a}, b = {b}"
            );
        }
    }
}

/// `z = Z_B + 1` sits inside the `Z` window, but its mirror is below the
/// `Zbar` floor: the nearest encodable `zbar` leaves `z + zbar = 1`, and
/// the ring relation sees the changed `z` as well.
#[test]
fn z_past_the_bound_rejects_with_zbar_at_its_floor() {
    assert!(Family::Z.contains(i64::from(Z_B) + 1));
    assert!(!Family::Zbar.contains(-i64::from(Z_B) - 1));
    let (records, signatures) = fixture(1, 0x6d6c_1009);
    let witnesses = witnesses(&records, &signatures).expect("honest witness");
    let setup = ProverSetup::new(1).expect("prover setup");
    let verifier = setup.verifier().expect("verifier");
    let (m, j) = (3, 100);
    let honest_zbar = -witnesses[0].z[m * N + j];
    for (z, zbar) in [(Z_B + 1, -Z_B), (Z_B + 1, honest_zbar), (-Z_B, Z_B + 1)] {
        let proof = tampered(&records, &witnesses, &setup, |tables| {
            write_value(tables, Family::Z, m, j, z);
            write_value(tables, Family::Zbar, m, j, zbar);
        });
        assert_eq!(
            rejected(verify(&records, &proof, &verifier)),
            RejectionStage::Stage3,
            "z = {z}, zbar = {zbar}"
        );
    }
}

/// A hint cannot be moved onto a coefficient whose `u` lies in `U(0)`: the
/// hinted distance `a = u - L(+1)` or `b = H(-1) - u` is negative there, so
/// any in-window `a`, `b` breaks (4.3) or, when they do sum to `D(s)`, moves
/// `u` and breaks (4.1); lowering the slack to keep (4.4) does not help.
#[test]
fn moving_a_hint_onto_an_unhinted_coefficient_rejects() {
    let (records, signatures) = fixture(1, 0x6d6c_100a);
    let witnesses = witnesses(&records, &signatures).expect("honest witness");
    let setup = ProverSetup::new(1).expect("prover setup");
    let verifier = setup.verifier().expect("verifier");
    let kappa = 1;
    let j = (0..N)
        .find(|&j| witnesses[0].s[kappa * N + j] == 0)
        .expect("an unhinted coefficient");
    let index = kappa * N + j;
    let indicators = indicators(&witnesses[0].w1_bytes)[index];
    let u = witnesses[0].a[index] + indicators.lower(0);
    let sigma = witnesses[0].sigma;
    assert!(sigma >= 1, "the record spends its whole hint budget");
    assert!(u - indicators.lower(1) < 0, "the hinted a is negative");
    assert!(indicators.upper(-1) - u < 0, "the hinted b is negative");
    let modulus = 1 << 20;
    let cases = [
        // s = +1 with a, b summing to D(+1): (4.3) holds and u moves to L(+1).
        (1, 0, indicators.length(1), sigma),
        // The same with the slack lowered so that (4.4) holds as well.
        (1, 0, indicators.length(1), sigma - 1),
        // s = +1 with the hinted a wrapped into its window.
        (
            1,
            (u - indicators.lower(1)).rem_euclid(modulus),
            indicators.upper(1) - u,
            sigma - 1,
        ),
        // s = -1 with the hinted a and the negative b clamped at zero.
        (-1, u - indicators.lower(-1), 0, sigma - 1),
    ];
    for (s, a, b, slack) in cases {
        assert!(Family::A.contains(i64::from(a)) && Family::B.contains(i64::from(b)));
        let proof = tampered(&records, &witnesses, &setup, |tables| {
            write_value(tables, Family::S, kappa, j, s);
            write_value(tables, Family::A, kappa, j, a);
            write_value(tables, Family::B, kappa, j, b);
            write_value(tables, Family::Sigma, 0, 0, slack);
        });
        assert_eq!(
            rejected(verify(&records, &proof, &verifier)),
            RejectionStage::Stage3,
            "s = {s}, a = {a}, b = {b}, slack = {slack}"
        );
    }
}

/// Padded rows are held to the padded witness against `A = 0`, `T = 0`,
/// `W = 0` and `e = e_top = 0`: every identity of Section 4 is live there, so
/// an `a`, `s`, `v`, `z` or slack that leaves the padded witness is refused.
/// Only a mirrored `(z, zbar)` pair passes, since no public weight
/// multiplies a padded `z` and a padded row names no record.
#[test]
fn padded_rows_are_held_to_the_padded_witness() {
    let (records, signatures) = fixture(3, 0x6d6c_100b);
    let witnesses = witnesses(&records, &signatures).expect("honest witnesses");
    let setup = ProverSetup::new(3).expect("prover setup");
    let verifier = setup.verifier().expect("verifier");
    assert_eq!(setup.shape().padded, 4);
    let row = 3 * N;
    let cell = row + 5;
    for case in 0..6 {
        let proof = tampered(&records, &witnesses, &setup, |tables| match case {
            // a + b = D(0) still holds, but the ring relation reads a = gamma2.
            0 => {
                write_value(tables, Family::A, K - 1, cell, GAMMA2 + 1);
                write_value(tables, Family::B, K - 1, cell, GAMMA2 - 1);
            }
            1 => write_value(tables, Family::S, 0, cell, 1),
            2 => write_value(tables, Family::V, 2, cell, 1),
            3 => write_value(tables, Family::Z, 1, cell, 1),
            4 => write_value(tables, Family::Sigma, 0, row, OMEGA_I32 + 1),
            _ => write_value(tables, Family::Sigma, 0, row, OMEGA_I32 - 1),
        });
        assert_eq!(
            rejected(verify(&records, &proof, &verifier)),
            RejectionStage::Stage3,
            "case {case}"
        );
    }
    let proof = tampered(&records, &witnesses, &setup, |tables| {
        write_value(tables, Family::Z, 1, cell, 1);
        write_value(tables, Family::Zbar, 1, cell, -1);
    });
    verify(&records, &proof, &verifier).expect("a padded z has no weight and no record");
}

/// An accepted signature with a quotient no honest signer reaches (the
/// extreme-quotient fixture, under a key with `t1 = 0`) aggregates beside
/// honest records, and the proof verifies.
#[test]
fn extreme_quotient_signature_aggregates() {
    let (mut records, mut signatures) = fixture(2, 0x6d6c_e000);
    let (public_key, message, signature) = extreme_quotient_record(0x6d6c_e000);
    records.insert(1, Record::new(PublicKeyBytes::from(public_key), message));
    signatures.insert(
        1,
        SignatureBytes::parse(&signature).expect("fixture signature"),
    );
    let witnesses = witnesses(&records, &signatures).expect("accepted signatures");
    let quotient = |index: usize| witnesses[index].v.iter().map(|v| v.abs()).max();
    assert!(quotient(1) > Some(1 << 24));
    assert!(quotient(0) < Some(1 << 24) && quotient(2) < Some(1 << 24));
    let setup = ProverSetup::new(3).expect("prover setup");
    let (proof, _) = prove(&records, &witnesses, &setup).expect("proof");
    let verifier = VerifierSetup::new(3).expect("standalone verifier");
    verify(&records, &proof, &verifier).expect("verifies");
    // The honest neighbors alone do not explain the proof.
    let mut swapped = records.clone();
    swapped.swap(0, 1);
    assert!(verify(&swapped, &proof, &verifier).is_err());
}

#[test]
fn round_trips_at_small_batches() {
    for count in [1, 2, 3, 8] {
        let trip = round_trip(count, 0x6d6c_0000 + count as u64);
        assert_eq!(trip.prove_metrics.padded_records, count.next_power_of_two());
        assert_eq!(trip.prove_metrics.w1_bytes, W1_WIRE_BYTES * count);
        assert_eq!(trip.verify_metrics.pcs_bytes, trip.prove_metrics.pcs_bytes);
        // A standalone verifier setup derives the same public matrix.
        let standalone = VerifierSetup::new(count).expect("standalone verifier");
        verify(&trip.records, &trip.proof, &standalone).expect("standalone verifies");
    }
}

#[test]
fn round_trip_at_sixty_four_records() {
    let trip = round_trip(64, 0x6d6c_0040);
    assert_eq!(trip.prove_metrics.padded_records, 64);
    assert_eq!(trip.setup.records(), 64);
}

#[test]
fn round_trip_at_the_record_cap() {
    let trip = round_trip(MAX_RECORDS, 0x6d6c_0100);
    assert_eq!(trip.prove_metrics.padded_records, 256);
    assert_eq!(trip.setup.shape().physical_vars(), 16);
    assert_eq!(trip.setup.shape().rounds(), 16);
}

#[test]
fn signer_set_records_prove_and_verify_identically() {
    let count = 3;
    let (records, signatures) = fixture(count, 0x6d6c_0500);
    let (set, from_set) = set_records(&records);
    assert_eq!(set.len(), count);
    assert!(!set.is_empty());
    for (index, record) in records.iter().enumerate() {
        assert_eq!(set.key(index), Some(record.public_key()));
        assert_eq!(from_set[index].public_key(), record.public_key());
    }
    // The statement does not see how a key was named.
    assert_eq!(from_set, records);

    let raw_witnesses = witnesses(&records, &signatures).expect("raw witnesses");
    let set_witnesses = witnesses(&from_set, &signatures).expect("set witnesses");
    assert_eq!(raw_witnesses, set_witnesses);

    let setup = ProverSetup::new(count).expect("prover setup");
    let verifier = setup.verifier().expect("verifier");
    let (raw_proof, _) = prove(&records, &raw_witnesses, &setup).expect("raw proof");
    let (set_proof, _) = prove(&from_set, &set_witnesses, &setup).expect("set proof");
    assert_eq!(raw_proof, set_proof);
    verify(&from_set, &raw_proof, &verifier).expect("set records verify the raw proof");
    verify(&records, &set_proof, &verifier).expect("raw records verify the set proof");

    // Naming another key of the set is another statement.
    let mut swapped = from_set.clone();
    swapped[0] = set
        .record(1, records[0].message().to_vec())
        .expect("signer in the set");
    assert!(set.key(set.len()).is_none());
    assert!(set.record(set.len(), Vec::new()).is_none());
    assert!(matches!(
        rejected(verify(&swapped, &raw_proof, &verifier)),
        RejectionStage::Grinding | RejectionStage::Stage1 | RejectionStage::Stage3
    ));
}

#[test]
fn record_with_hints_round_trips() {
    // ML-DSA signatures almost always carry hints; the search makes the
    // precondition explicit rather than relying on one seed.
    let mut seed = 0x6d6c_4000;
    let weight = loop {
        let (records, signatures) = fixture(1, seed);
        let witness = witnesses(&records, &signatures).expect("honest witness");
        let weight = witness[0].hint_weight();
        if weight >= 1 {
            break weight;
        }
        seed += 1;
    };
    let trip = round_trip(1, seed);
    let witness = &trip.witnesses[0];
    assert_eq!(witness.hint_weight(), weight);
    assert!(weight <= OMEGA_I32 as usize);
    assert_eq!(witness.sigma + weight as i32, OMEGA_I32);
    assert!(witness.s.iter().all(|&s| (-1..=1).contains(&s)));
    eprintln!("mldsa record with hints: seed {seed:#x}, weight {weight}");
}

#[test]
fn tampered_w1_value_rejects() {
    let trip = round_trip(3, 0x6d6c_1001);
    // The next `w1` value at one coefficient, so the block stays a canonical
    // `w1Encode` output and only the proof can refuse it.
    for (record, kappa, j) in [(0, 0, 0), (0, K - 1, N - 1), (1, 0, 200)] {
        let mut tampered = trip.proof.clone();
        let block =
            HEADER_BYTES + record * W1_WIRE_BYTES..HEADER_BYTES + (record + 1) * W1_WIRE_BYTES;
        let mut w1 = W1Bytes::from_wire(&tampered[block.clone()])
            .expect("honest block")
            .decode();
        w1[kappa][j] = (w1[kappa][j] + 1) % W1_VALUES;
        tampered[block].copy_from_slice(&W1Bytes::encode(&w1).to_wire());
        assert!(matches!(
            rejected(verify(&trip.records, &tampered, &trip.verifier)),
            RejectionStage::Grinding | RejectionStage::Stage1 | RejectionStage::Stage3
        ));
    }
}

/// The checks above stop at the first work predicate, because a changed
/// statement changes every challenge. This prover instead commits to the
/// checked witnesses and runs the protocol honestly for the changed
/// statement, work included, so Fiat-Shamir has nothing to object to and
/// the relation instances alone must refuse: another `w1`, another message
/// and another key each move the public target of (4.1).
#[test]
fn relation_refuses_a_statement_the_witness_does_not_satisfy() {
    let (records, signatures) = fixture(2, 0x6d6c_1010);
    let honest = witnesses(&records, &signatures).expect("honest witnesses");
    let setup = ProverSetup::new(2).expect("prover setup");
    let verifier = setup.verifier().expect("verifier");
    let honest_w1: Vec<W1Bytes> = honest.iter().map(|w| w.w1_bytes.clone()).collect();

    let claim = |claimed: &[Record], w1: Vec<W1Bytes>, what: &str| {
        let (proof, _) =
            prove_claiming(&records, &honest, &setup, claimed, w1).expect("the prover runs");
        assert_eq!(
            rejected(verify(claimed, &proof, &verifier)),
            RejectionStage::Stage3,
            "{what}"
        );
    };

    // The honest claim through the same hook verifies, so the hook itself
    // is not what the verifier refuses.
    let (proof, _) = prove_claiming(&records, &honest, &setup, &records, honest_w1.clone())
        .expect("the prover runs");
    verify(&records, &proof, &verifier).expect("the honest claim verifies");

    let mut w1 = honest_w1[1].decode();
    w1[K - 1][N - 1] = (w1[K - 1][N - 1] + 1) % W1_VALUES;
    claim(
        &records,
        vec![honest_w1[0].clone(), W1Bytes::encode(&w1)],
        "another w1",
    );

    let mut message = records[0].message().to_vec();
    message.push(0x5a);
    let changed = vec![
        Record::new(records[0].public_key().clone(), message),
        records[1].clone(),
    ];
    claim(&changed, honest_w1.clone(), "another message");

    let (other, _) = fixture(1, 0x6d6c_2010);
    let changed = vec![
        records[0].clone(),
        Record::new(other[0].public_key().clone(), records[1].message().to_vec()),
    ];
    claim(&changed, honest_w1.clone(), "another key");
}

/// A wire pair of `m^2` or more names no two `w1` fields, and accepting it
/// would give one `w1` two encodings. The decoder refuses it before any
/// derivation. Only `m = 44` leaves such pairs (11 bits for 1,936 values);
/// for `m = 16` every byte is a pair.
#[test]
fn non_canonical_w1_field_is_malformed() {
    let trip = round_trip(2, 0x6d6c_100c);
    let mut tampered = trip.proof.clone();
    // All ones in the first pair of the second record.
    let block = HEADER_BYTES + W1_WIRE_BYTES;
    for bit in 0..W1_PAIR_BITS {
        tampered[block + bit / 8] |= 1 << (bit % 8);
    }
    let outcome = verify(&trip.records, &tampered, &trip.verifier);
    if W1_VALUES * W1_VALUES < 1 << W1_PAIR_BITS {
        assert!(matches!(
            outcome,
            Err(Error::MalformedProof(MalformedProof::NonCanonicalEncoding))
        ));
    } else {
        assert!(matches!(
            rejected(outcome),
            RejectionStage::Grinding | RejectionStage::Stage1 | RejectionStage::Stage3
        ));
    }
}

/// The header names the parameter set, so a proof of the other set is
/// refused as such rather than read with this set's block sizes.
#[test]
fn other_parameter_set_byte_is_refused() {
    let trip = round_trip(1, 0x6d6c_100d);
    assert_eq!(trip.proof[wire::PARAMETER_SET_OFFSET], PARAMETER_SET);
    let other = if PARAMETER_SET == 44 { 65 } else { 44 };
    let mut tampered = trip.proof.clone();
    tampered[wire::PARAMETER_SET_OFFSET] = other;
    assert!(matches!(
        verify(&trip.records, &tampered, &trip.verifier),
        Err(Error::MalformedProof(MalformedProof::UnknownParameterSet { parameter_set }))
            if parameter_set == other
    ));
}

#[test]
fn tampered_committed_digit_rejects() {
    let (records, signatures) = fixture(2, 0x6d6c_1002);
    let witnesses = witnesses(&records, &signatures).expect("honest witnesses");
    let setup = ProverSetup::new(2).expect("prover setup");
    let verifier = setup.verifier().expect("verifier");
    // Stay inside the alphabet so the range stages still hold and only the
    // relation instances can refuse the edited witness: a Z, a Zbar, a B and
    // a V digit at coefficient 7 of the second record, and a Sigma digit at
    // its coefficient 0, the cell (4.4) reads the slack from.
    for (source, cell) in [
        (Family::Z.first_source(), N + 7),
        (Family::Zbar.first_source() + 5, N + 7),
        (Family::B.first_source() + 16, N + 7),
        (Family::V.first_source(), N + 7),
        (SOURCE_COUNT - 1, N),
    ] {
        let (proof, _) = prove_with_table_tamper(&records, &witnesses, &setup, |tables| {
            let table = tables.table_mut(source);
            table[cell] = if table[cell] == 7 { 6 } else { table[cell] + 1 };
        })
        .expect("the prover does not check the edited tables");
        assert_eq!(
            rejected(verify(&records, &proof, &verifier)),
            RejectionStage::Stage3,
            "source {source}"
        );
    }
    // An opened value that is not the committed table's evaluation fails
    // the terminal before the opening is checked.
    let (proof, _) = prove(&records, &witnesses, &setup).expect("honest proof");
    let mut tampered = proof.clone();
    // Everything up to the last stage-three opening has a shape-determined
    // length; the work nonces and the opening follow it.
    let openings_end = wire::ByteBreakdown::of(Shape::new(2).unwrap(), 0, 0).total - 8;
    tampered[openings_end - 5] ^= 1;
    assert_eq!(
        rejected(verify(&records, &tampered, &verifier)),
        RejectionStage::Stage3
    );
}

/// The exactness negatives of Section 9: each edit keeps every digit in the
/// alphabet, bypasses the native check, and breaks exactly the identity the
/// relaxed statement did not have.
#[test]
fn exactness_negatives_reject_at_stage_three() {
    let (records, signatures) = fixture(2, 0x6d6c_1006);
    let witnesses = witnesses(&records, &signatures).expect("honest witnesses");
    let setup = ProverSetup::new(2).expect("prover setup");
    let verifier = setup.verifier().expect("verifier");
    let (honest, _) = prove(&records, &witnesses, &setup).expect("honest proof");
    verify(&records, &honest, &verifier).expect("the honest proof verifies");

    // (a) A hint class moved from 0 to 1 at a live coefficient of the first
    // record, with a and b unchanged: a + b = D(0) but D(1) is claimed.
    let s_source = Family::S.first_source();
    let cell = (0..N)
        .find(|&j| witnesses[0].s[j] == 0)
        .expect("a coefficient without a hint");
    let (proof, _) = prove_with_table_tamper(&records, &witnesses, &setup, |tables| {
        let table = tables.table_mut(s_source);
        assert_eq!(table[cell], 0);
        table[cell] = 1;
    })
    .expect("the prover runs on the edited class");
    assert_eq!(
        rejected(verify(&records, &proof, &verifier)),
        RejectionStage::Stage3,
        "S digit"
    );

    // (b) The slack of the second record raised by 16 through its high
    // Sigma digit: weight + sigma exceeds omega. The honest digit is at most
    // `omega / 16 - 8`, so the raised one stays in the alphabet.
    let sigma_source = Family::Sigma.first_source() + 1;
    let (proof, _) = prove_with_table_tamper(&records, &witnesses, &setup, |tables| {
        let table = tables.table_mut(sigma_source);
        assert!(i32::from(table[N]) <= OMEGA_I32 / 16 - 8);
        table[N] += 1;
    })
    .expect("the prover runs on the edited slack");
    assert_eq!(
        rejected(verify(&records, &proof, &verifier)),
        RejectionStage::Stage3,
        "Sigma digit"
    );

    // (c) A Zbar digit of the first record edited so that z + zbar is
    // nonzero at one cell while z itself stays inside its window.
    let zbar_source = Family::Zbar.first_source();
    let (proof, _) = prove_with_table_tamper(&records, &witnesses, &setup, |tables| {
        let table = tables.table_mut(zbar_source);
        table[3] = if table[3] == 7 { 6 } else { table[3] + 1 };
    })
    .expect("the prover runs on the edited mirror");
    assert_eq!(
        rejected(verify(&records, &proof, &verifier)),
        RejectionStage::Stage3,
        "Zbar digit"
    );
}

#[test]
fn changed_message_or_public_key_rejects() {
    let trip = round_trip(3, 0x6d6c_1003);
    let mut changed = trip.records.clone();
    let mut message = changed[1].message().to_vec();
    message.push(0x5a);
    changed[1] = Record::new(changed[1].public_key().clone(), message);
    assert!(matches!(
        rejected(verify(&changed, &trip.proof, &trip.verifier)),
        RejectionStage::Grinding | RejectionStage::Stage1 | RejectionStage::Stage3
    ));

    let (other, _) = fixture(1, 0x6d6c_2003);
    let mut changed = trip.records.clone();
    changed[2] = Record::new(other[0].public_key().clone(), changed[2].message().to_vec());
    assert!(matches!(
        rejected(verify(&changed, &trip.proof, &trip.verifier)),
        RejectionStage::Grinding | RejectionStage::Stage1 | RejectionStage::Stage3
    ));

    let shorter = &trip.records[..2];
    assert!(matches!(
        verify(shorter, &trip.proof, &trip.verifier),
        Err(Error::StatementMismatch(_))
    ));
    let wrong_setup = VerifierSetup::new(2).expect("two-record verifier");
    assert!(matches!(
        verify(&trip.records, &trip.proof, &wrong_setup),
        Err(Error::UnsupportedBatch(_))
    ));
}

#[test]
fn truncated_proof_rejects() {
    let trip = round_trip(2, 0x6d6c_1004);
    let len = trip.proof.len();
    let header = HEADER_BYTES;
    for cut in [
        0,
        5,
        14,
        22,
        header,
        header + 100,
        header + 2 * W1_WIRE_BYTES + 64,
        len / 2,
        len - 1,
    ] {
        assert!(
            matches!(
                verify(&trip.records, &trip.proof[..cut], &trip.verifier),
                Err(Error::MalformedProof(MalformedProof::Truncated))
            ),
            "cut at {cut}"
        );
    }
    let mut longer = trip.proof.clone();
    longer.push(0);
    assert!(matches!(
        verify(&trip.records, &longer, &trip.verifier),
        Err(Error::MalformedProof(MalformedProof::TrailingBytes))
    ));
    let mut magic = trip.proof.clone();
    magic[0] ^= 1;
    assert!(matches!(
        verify(&trip.records, &magic, &trip.verifier),
        Err(Error::MalformedProof(MalformedProof::Magic))
    ));
    let mut version = trip.proof.clone();
    version[16] ^= 2;
    assert!(matches!(
        verify(&trip.records, &version, &trip.verifier),
        Err(Error::MalformedProof(MalformedProof::UnknownVersion {
            version: 3
        }))
    ));
    let mut element = trip.proof.clone();
    // A limb at the modulus is not canonical: the first stage-one round
    // starts right after the commitment payload.
    let first_limb = header + 2 * W1_WIRE_BYTES + wire::COMMITMENT_BYTES;
    element[first_limb..first_limb + 8].copy_from_slice(&(u64::MAX - 58).to_le_bytes());
    assert!(matches!(
        verify(&trip.records, &element, &trip.verifier),
        Err(Error::MalformedProof(
            MalformedProof::NonCanonicalFieldElement
        ))
    ));
    // A record count above the cap is refused before any size is derived.
    let mut oversized = trip.proof.clone();
    oversized[wire::PARAMETER_SET_OFFSET + 1..wire::PARAMETER_SET_OFFSET + 9]
        .copy_from_slice(&((MAX_RECORDS + 1) as u64).to_le_bytes());
    assert!(matches!(
        verify(&trip.records, &oversized, &trip.verifier),
        Err(Error::MalformedProof(MalformedProof::InvalidRecordCount {
            records
        })) if records == MAX_RECORDS + 1
    ));
}

/// Where the work nonces of a proof sit: they start where the stage-three
/// openings end, which the shape fixes, and their length is the part of the
/// PIOP bytes the shape does not fix.
fn shake256_hex(bytes: &[u8]) -> String {
    use core::fmt::Write as _;
    use shake::{ExtendableOutput as _, Update as _, XofReader as _};
    let mut hasher = shake::Shake256::default();
    hasher.update(bytes);
    let mut digest = [0u8; 32];
    hasher.finalize_xof().read(&mut digest);
    let mut hex = String::with_capacity(2 * digest.len());
    for byte in digest {
        write!(hex, "{byte:02x}").expect("writing to a string");
    }
    hex
}

/// The proof of a fixed two-record batch is pinned byte for byte: its
/// length, the digest of everything before the Akita opening (header, `w1`,
/// commitment, stage messages, work nonces) and the digest of the whole
/// proof. Keys, messages, signing randomness, the setup seed and the prover
/// are deterministic, so any drift is a change of the statement encoding,
/// the transcript, the wire or the pinned Akita revision, and has to be a
/// deliberate one: update the constants of the parameter-set module
/// together with the wire version when it is.
#[test]
fn proof_bytes_match_the_golden_vector() {
    let trip = round_trip(2, 0x601d);
    let opening = trip.proof.len() - trip.verify_metrics.pcs_bytes;
    let actual = (
        trip.proof.len(),
        shake256_hex(&trip.proof[..opening]),
        shake256_hex(&trip.proof),
    );
    let (len, piop, proof) = super::super::GOLDEN_VECTOR;
    assert_eq!(
        (actual.0, actual.1.as_str(), actual.2.as_str()),
        (len, piop, proof)
    );
}

fn work_range(trip: &RoundTrip) -> core::ops::Range<usize> {
    let fixed = wire::ByteBreakdown::of(trip.setup.shape(), 0, 0);
    let start = fixed.total - 8;
    start..start + (trip.prove_metrics.piop_bytes - fixed.piop)
}

/// The byte positions a sweep visits: the header, the work nonces and their
/// neighbours, the last bytes, and every `stride`-th byte in between.
fn sweep(trip: &RoundTrip, stride: usize) -> impl Iterator<Item = usize> + '_ {
    let work = work_range(trip);
    let len = trip.proof.len();
    (0..len).filter(move |&i| {
        i < HEADER_BYTES + 16
            || (work.start.saturating_sub(16)..work.end + 16).contains(&i)
            || i + 16 >= len
            || i % stride == 0
    })
}

/// One flipped bit anywhere in the frame is refused as malformed or as a
/// failed check. Nothing verifies, nothing panics, and nothing surfaces as
/// a backend error.
fn flips_are_refused(stride: usize) {
    let trip = round_trip(1, 0x6d6c_1011);
    let mut visited = 0;
    for position in sweep(&trip, stride) {
        let mut tampered = trip.proof.clone();
        tampered[position] ^= 1 << (position % 8);
        let outcome = verify(&trip.records, &tampered, &trip.verifier);
        assert!(
            matches!(
                outcome,
                Err(Error::MalformedProof(_) | Error::ProofRejected { .. })
            ),
            "byte {position} of {}: {outcome:?}",
            trip.proof.len()
        );
        visited += 1;
    }
    eprintln!("mldsa flip sweep: {visited} of {} bytes", trip.proof.len());
}

#[test]
fn sampled_bit_flips_are_refused() {
    flips_are_refused(251);
}

#[test]
#[ignore = "flips one bit in every byte of a proof; minutes"]
fn every_byte_flip_is_refused() {
    flips_are_refused(1);
}

/// Every proper prefix of a frame is malformed: no cut leaves a shorter
/// valid frame, and no cut reaches a check.
fn prefixes_are_malformed(stride: usize) {
    let trip = round_trip(2, 0x6d6c_1012);
    for cut in sweep(&trip, stride) {
        let outcome = verify(&trip.records, &trip.proof[..cut], &trip.verifier);
        assert!(
            matches!(outcome, Err(Error::MalformedProof(_))),
            "cut at {cut} of {}: {outcome:?}",
            trip.proof.len()
        );
    }
}

#[test]
fn sampled_prefixes_are_malformed() {
    prefixes_are_malformed(61);
}

#[test]
#[ignore = "decodes every prefix of a proof; minutes"]
fn every_prefix_is_malformed() {
    prefixes_are_malformed(1);
}

/// A nonce other than the one the prover found is a canonical frame that
/// fails a work predicate, at its own site or, with probability `2^-g`,
/// at a later one.
#[test]
fn another_work_nonce_is_rejected() {
    let trip = round_trip(2, 0x6d6c_1013);
    let work = work_range(&trip);
    assert!(!work.is_empty());
    for position in [work.start, work.start + work.len() / 2, work.end - 1] {
        let mut tampered = trip.proof.clone();
        // Stay inside one LEB128 byte: keep the continuation bit, change
        // the low payload bit.
        tampered[position] ^= 1;
        let outcome = verify(&trip.records, &tampered, &trip.verifier);
        assert!(
            matches!(
                outcome,
                Err(Error::ProofRejected { .. }
                    | Error::MalformedProof(MalformedProof::NonceEncoding))
            ),
            "nonce byte {position}: {outcome:?}"
        );
    }
}

#[test]
fn native_refusals_surface_with_their_record() {
    let (records, mut signatures) = fixture(2, 0x6d6c_1005);
    let mut bytes = *signatures[1].as_bytes();
    bytes[C_TILDE_BYTES + 10] ^= 1;
    signatures[1] = SignatureBytes::parse(&bytes).expect("a flipped z byte still parses");
    let error = witnesses(&records, &signatures).expect_err("the flipped signature is refused");
    assert!(error.to_string().contains("backend"));
    let source = std::error::Error::source(&error)
        .expect("record error")
        .to_string();
    assert!(source.starts_with("record 1:"), "{source}");
}

#[test]
fn setup_support_follows_the_catalog() {
    for records in 1..=16 {
        assert!(ProverSetup::supports(records), "{records}");
    }
    for records in [32, 33, 64, 128, 255, MAX_RECORDS] {
        assert!(VerifierSetup::supports(records), "{records}");
    }
    for records in [0, MAX_RECORDS + 1, 1 << 14, usize::MAX] {
        assert!(!ProverSetup::supports(records), "{records}");
    }
    for (records, physical_vars) in [(1, 13), (32, 13), (33, 14), (64, 14), (128, 15), (256, 16)] {
        assert_eq!(
            Shape::new(records).unwrap().physical_vars(),
            physical_vars,
            "{records}"
        );
    }
}

/// `K_{h,z}[j]` from its definition (8.2): a quadratic scan.
fn kernel_from_definition(h: &[i64], z: &[E]) -> Vec<E> {
    let n = h.len();
    let weights = eq_table(z);
    (0..n)
        .map(|j| {
            h.iter()
                .enumerate()
                .fold(E::zero(), |sum, (a, &coefficient)| {
                    let term = E::from_i64(coefficient) * weights[(a + j) % n];
                    if a + j < n {
                        sum + term
                    } else {
                        sum - term
                    }
                })
        })
        .collect()
}

fn adjoint_lifted(h: &[i64]) -> Vec<E> {
    let n = h.len();
    (0..n)
        .map(|j| {
            if j == 0 {
                E::from_i64(h[0])
            } else {
                -E::from_i64(h[n - j])
            }
        })
        .collect()
}

#[test]
fn factorized_transform_matches_the_kernel_definition() {
    let mut transcript = TestTranscript::new(b"mldsa transform test");
    for bits in [1_usize, 3, 8] {
        let n = 1_usize << bits;
        let h: Vec<i64> = (0..n)
            .map(|a| (a as i64 * 7_919 + 13) % 8_380_417 - 4_190_208)
            .collect();
        for point in [
            vec![E::zero(); bits],
            vec![E::one(); bits],
            sample_point(&mut transcript, "z", bits).unwrap(),
        ] {
            assert_eq!(
                negacyclic_eq_transform(&adjoint_lifted(&h), &point),
                kernel_from_definition(&h, &point),
                "bits {bits}"
            );
        }
    }
}

#[test]
fn lambda_trie_matches_the_direct_sum() {
    let mut transcript = TestTranscript::new(b"mldsa lambda test");
    for bits in [1_usize, 2, 5, 8] {
        let n = 1 << bits;
        let l = sample_point(&mut transcript, "l", bits).unwrap();
        let r = sample_point(&mut transcript, "r", bits).unwrap();
        let eq_l = eq_table(&l);
        let eq_r = eq_table(&r);
        let expected: Vec<E> = (0..n)
            .map(|a| {
                (0..n).fold(E::zero(), |sum, j| {
                    let term = eq_r[j] * eq_l[(a + j) % n];
                    if a + j < n {
                        sum + term
                    } else {
                        sum - term
                    }
                })
            })
            .collect();
        assert_eq!(lambda_values(&l, &r), expected, "bits {bits}");
    }
}

#[test]
fn trie_matches_the_materialised_weights_at_small_shapes() {
    let mut transcript = TestTranscript::new(b"mldsa public weights test");
    for count in [2_usize, 3] {
        let (records, signatures) = fixture(count, 0x6d6c_3000 + count as u64);
        let witnesses = witnesses(&records, &signatures).unwrap();
        let w1: Vec<_> = witnesses.iter().map(|w| w.w1_bytes.clone()).collect();
        let derived = derive_records(&records, &w1);
        let shape = Shape::new(count).unwrap();
        let psi: [E; K] = sample_point(&mut transcript, "psi", K)
            .unwrap()
            .try_into()
            .unwrap();
        let tau_ring = sample_point(&mut transcript, "tau", shape.rounds()).unwrap();
        let point = sample_point(&mut transcript, "r3", shape.rounds()).unwrap();
        let tables = public_weights(shape, &derived, &psi, &tau_ring);
        let at_point = weights_at(&derived, &psi, &tau_ring, &point);
        for (m, table) in tables.iter().enumerate() {
            assert_eq!(table.len(), shape.cells());
            assert!(table[count * N..].iter().all(E::is_zero), "padded rows");
            assert_eq!(evaluate_mle(table, &point), at_point[m], "N={count} m={m}");
        }
    }
}

/// The (4.0) evaluations from the three sums of Section 4 equal the
/// multilinear evaluations of the materialized product tables, and the
/// tables are `eq(tau_ring, x)` times the cell's interpolant coefficients.
#[test]
fn class_products_match_the_materialised_tables_at_small_shapes() {
    let mut transcript = TestTranscript::new(b"mldsa class tables test");
    let half = E::from_u64(2).inverse().unwrap();
    for count in [1_usize, 3] {
        let (records, signatures) = fixture(count, 0x6d6c_3100 + count as u64);
        let witnesses = witnesses(&records, &signatures).unwrap();
        let w1: Vec<_> = witnesses.iter().map(|w| w.w1_bytes.clone()).collect();
        let derived = derive_records(&records, &w1);
        let shape = Shape::new(count).unwrap();
        let tau_ring = sample_point(&mut transcript, "tau", shape.rounds()).unwrap();
        let point = sample_point(&mut transcript, "r3", shape.rounds()).unwrap();
        let eq_ring = eq_table(&tau_ring);
        let tables = class_tables(shape, &derived, &eq_ring);
        let sums = class_sums(&derived, &eq_ring);
        let (etilde, etilde_top) = class_sums_at(&derived, &eq_ring, &eq_table(&point));
        let evaluations = class_evaluations(eq_evaluation(&tau_ring, &point), &etilde, &etilde_top);
        let scalar = |x: i32| E::from_i64(i64::from(x)) * half;
        for kappa in 0..K {
            let mut e_sum = E::zero();
            let mut e_at = E::zero();
            let eq_point = eq_table(&point);
            for (cell, &eq) in eq_ring.iter().enumerate() {
                let (e, e_top) = derived.get(cell / N).map_or((0, 0), |record| {
                    let indicators = record.indicators[kappa * N + cell % N];
                    (indicators.e, indicators.e_top)
                });
                let class = &tables[kappa];
                assert_eq!(class.lambda1[cell], eq * scalar(3 * GAMMA2 + 1 - e));
                assert_eq!(class.lambda2[cell], eq * scalar(GAMMA2 + 1 - e));
                assert_eq!(class.delta1[cell], eq * scalar(e_top));
                assert_eq!(
                    class.delta2[cell],
                    eq * scalar(-2 * GAMMA2 - 2 + 2 * e + e_top)
                );
                if e == 1 {
                    e_sum += eq;
                    e_at += eq * eq_point[cell];
                }
            }
            assert_eq!(sums[kappa], e_sum, "N={count} kappa={kappa}");
            assert_eq!(etilde[kappa], e_at, "N={count} kappa={kappa}");
            let class = &tables[kappa];
            let expected = &evaluations[kappa];
            assert_eq!(evaluate_mle(&class.lambda1, &point), expected.lambda1);
            assert_eq!(evaluate_mle(&class.lambda2, &point), expected.lambda2);
            assert_eq!(evaluate_mle(&class.delta1, &point), expected.delta1);
            assert_eq!(evaluate_mle(&class.delta2, &point), expected.delta2);
        }
    }
}
