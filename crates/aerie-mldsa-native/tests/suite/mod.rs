//! Differential tests against the Mysten `mldsa-native` wrapper, the native
//! and digit rows of `specs/mldsa.md` Section 9.
//!
//! The wrapper is the oracle: a record it accepts must yield an exact
//! witness, and the witness must satisfy every identity of Section 4
//! against targets that an independent schoolbook product recomputes here.
//!
//! `tests/native.rs` compiles this module once per parameter set, with
//! `super::native` naming the set under test.

use super::native::{
    check_witness, decode_public,
    digits::{digit_tables, source, table_value, Family, SOURCE_COUNT, V_WORST_CASE},
    exact_witness,
    hash::challenge_hash,
    indicators,
    params::{
        C_TILDE_BYTES, GAMMA2, HINT_BYTES, K, L, N, NAME, OMEGA, OMEGA_I32, Q, SIGNATURE_BYTES,
        TAU, U_INFINITY_BOUND, W1_VALUES, Z_B, Z_POLY_BYTES,
    },
    signer::{extreme_quotient_record, honest_records, wrapper_verifies},
    verifier_targets, DecodedPublicKey, Error, PublicKeyBytes, SignatureBytes, VerifierTargets,
    W1Bytes, Witness,
};

struct Record {
    public_key: PublicKeyBytes,
    message: Vec<u8>,
    signature: SignatureBytes,
}

fn records(count: usize, seed: u64) -> Vec<Record> {
    honest_records(count, seed)
        .into_iter()
        .map(|(public_key, message, signature)| Record {
            public_key: PublicKeyBytes::parse(&public_key).unwrap(),
            message,
            signature: SignatureBytes::parse(&signature).unwrap(),
        })
        .collect()
}

fn derive(record: &Record) -> (DecodedPublicKey, Witness, VerifierTargets) {
    let decoded = decode_public(&record.public_key);
    let witness = exact_witness(&record.public_key, &record.message, &record.signature)
        .expect("honest record");
    let targets = verifier_targets(&record.public_key, &record.message, &witness.w1_bytes);
    (decoded, witness, targets)
}

/// Independent integer negacyclic product: the plain double loop with the
/// `X^256 = -1` fold, not the crate's accumulator.
fn naive_product(a: &[i32; N], b: &[i32]) -> [i64; N] {
    let mut out = [0_i64; N];
    for i in 0..N {
        for j in 0..N {
            let term = i64::from(a[i]) * i64::from(b[j]);
            if i + j < N {
                out[i + j] += term;
            } else {
                out[i + j - N] -= term;
            }
        }
    }
    out
}

/// `u = a + L(s)` per coefficient, from the witness and the public `w1`.
fn recover_u(witness: &Witness) -> Vec<i32> {
    indicators(&witness.w1_bytes)
        .iter()
        .zip(&witness.a)
        .zip(&witness.s)
        .map(|((indicators, &a), &s)| a + indicators.lower(i32::from(s)))
        .collect()
}

/// `A z - u - q v`, which (4.1) says equals `T`.
fn relation_sum(decoded: &DecodedPublicKey, witness: &Witness) -> Vec<[i64; N]> {
    let u = recover_u(witness);
    (0..K)
        .map(|kappa| {
            let mut sum = [0_i64; N];
            for m in 0..L {
                let product = naive_product(&decoded.a[kappa][m], &witness.z[m * N..(m + 1) * N]);
                for (s, p) in sum.iter_mut().zip(product) {
                    *s += p;
                }
            }
            for (j, s) in sum.iter_mut().enumerate() {
                let index = kappa * N + j;
                *s -= i64::from(u[index]) + i64::from(Q) * i64::from(witness.v[index]);
            }
            sum
        })
        .collect()
}

fn max_abs(values: &[i32]) -> i32 {
    values.iter().map(|v| v.abs()).max().unwrap()
}

#[test]
fn wrapper_signatures_verify_natively_and_t_matches_the_relation() {
    for record in records(8, 1) {
        assert!(wrapper_verifies(
            record.public_key.as_bytes(),
            &record.message,
            record.signature.as_bytes()
        ));
        let (decoded, witness, targets) = derive(&record);
        check_witness(&decoded, &targets.t, &witness.w1_bytes, &witness).unwrap();
        assert_eq!(decoded.bytes, record.public_key);

        // The hash chain closes on our recomputed `w1`: the only oracle for
        // `w1Encode(UseHint(h, w'_approx))` equal to the signer's bytes.
        assert_eq!(
            challenge_hash(&targets.mu, witness.w1_bytes.as_bytes()),
            *record.signature.c_tilde()
        );
        assert_eq!(targets.c_tilde, *record.signature.c_tilde());
        assert_eq!(targets.c.iter().filter(|&&c| c != 0).count(), TAU);

        // (4.1) against the independent product: T is the relation's sum.
        for (kappa, sum) in relation_sum(&decoded, &witness).into_iter().enumerate() {
            for (j, &s) in sum.iter().enumerate() {
                assert_eq!(s, i64::from(targets.t[kappa][j]), "kappa {kappa}, j {j}");
            }
        }

        // The accepted set of Section 2 and the windows of Section 3.
        assert!(max_abs(&witness.z) <= Z_B);
        assert!(max_abs(&recover_u(&witness)) <= U_INFINITY_BOUND);
        assert!(witness.a.iter().all(|&a| (0..=2 * GAMMA2).contains(&a)));
        assert!(witness.b.iter().all(|&b| (0..=2 * GAMMA2).contains(&b)));
        assert!(witness.s.iter().all(|&s| s.abs() <= 1));
        assert!(max_abs(&witness.v) < 1 << 27);
        assert!(decoded
            .a
            .iter()
            .flatten()
            .flatten()
            .all(|&c| c.abs() <= (Q - 1) / 2));
        assert!(targets.t.iter().flatten().all(|&c| c.abs() <= (Q - 1) / 2));
    }
}

/// Section 9: `s^2` is the signature's decoded hint bit at every
/// coefficient, the weight stays within `omega`, and `sigma` is the rest.
#[test]
fn derived_classes_are_the_signatures_hints_over_64_records() {
    let batch = records(64, 8);
    let (mut z, mut u, mut v, mut weight_max, mut hinted) = (0, 0, 0, 0, 0);
    for record in &batch {
        let (decoded, witness, targets) = derive(record);
        check_witness(&decoded, &targets.t, &witness.w1_bytes, &witness).unwrap();
        let hint = record.signature.decode().hint;
        for (index, (&s, &hint)) in witness.s.iter().zip(hint.iter().flatten()).enumerate() {
            assert_eq!(s != 0, hint, "kappa {}, j {}", index / N, index % N);
        }
        let weight = witness.hint_weight();
        assert!(weight <= OMEGA);
        assert_eq!(weight + usize::try_from(witness.sigma).unwrap(), OMEGA);
        hinted += weight;
        weight_max = weight_max.max(weight);
        z = z.max(max_abs(&witness.z));
        u = u.max(max_abs(&recover_u(&witness)));
        v = v.max(max_abs(&witness.v));
    }
    assert!(hinted > 0, "honest {NAME} signatures carry hints");
    eprintln!(
        "64 records: max |z| = {z} (2^{:.2}), max |u| = {u} (2^{:.2}), max |v| = {v} (2^{:.2}), max weight = {weight_max}",
        f64::from(z).log2(),
        f64::from(u).log2(),
        f64::from(v).log2()
    );
    assert!(z <= Z_B);
    assert!(u <= U_INFINITY_BOUND);
    assert!(v < 1 << 27);
}

#[test]
fn flipped_w1_bit_breaks_the_relation() {
    let record = &records(1, 2)[0];
    let (decoded, witness, targets) = derive(record);
    // The next `w1` value at one coefficient: still a canonical encoding.
    let mut w1 = witness.w1_bytes.decode();
    w1[0][201] = (w1[0][201] + 1) % W1_VALUES;
    let tampered_w1 = W1Bytes::encode(&w1);
    let tampered = verifier_targets(&record.public_key, &record.message, &tampered_w1);
    assert_ne!(tampered.c_tilde, targets.c_tilde);
    assert_ne!(tampered.t, targets.t);
    // The tampered `w1` changes `T` through the challenge; with the honest
    // class tables the ring relation is what fails.
    assert_eq!(
        check_witness(&decoded, &tampered.t, &witness.w1_bytes, &witness),
        Err(Error::Relation)
    );
    assert!(check_witness(&decoded, &tampered.t, &tampered_w1, &witness).is_err());
}

#[test]
fn flipped_c_tilde_bit_is_refused() {
    let record = &records(1, 3)[0];
    let mut bytes = *record.signature.as_bytes();
    bytes[5] ^= 0x01;
    let signature = SignatureBytes::parse(&bytes).unwrap();
    assert_eq!(
        exact_witness(&record.public_key, &record.message, &signature),
        Err(Error::Challenge)
    );
    assert!(!wrapper_verifies(
        record.public_key.as_bytes(),
        &record.message,
        &bytes
    ));
}

#[test]
fn flipped_z_bit_is_refused() {
    let record = &records(1, 4)[0];
    for (byte, mask) in [
        (C_TILDE_BYTES, 0x01),
        (C_TILDE_BYTES + Z_POLY_BYTES * 2 + 17, 0x40),
        (C_TILDE_BYTES + Z_POLY_BYTES * L - 1, 0x08),
    ] {
        let mut bytes = *record.signature.as_bytes();
        bytes[byte] ^= mask;
        let signature = SignatureBytes::parse(&bytes).unwrap();
        let refused = exact_witness(&record.public_key, &record.message, &signature);
        assert!(
            matches!(refused, Err(Error::Challenge | Error::ZBound)),
            "{refused:?}"
        );
        assert!(!wrapper_verifies(
            record.public_key.as_bytes(),
            &record.message,
            &bytes
        ));
    }
}

/// Moving one hint bit keeps the block canonical but changes `w1` at that
/// coefficient, so the challenge no longer closes; the wrapper agrees.
#[test]
fn moved_hint_bit_is_refused() {
    let record = &records(1, 9)[0];
    let decoded = record.signature.decode();
    let (kappa, j) = (0..K)
        .flat_map(|kappa| (0..N).map(move |j| (kappa, j)))
        .find(|&(kappa, j)| decoded.hint[kappa][j])
        .expect("fixture carries a hint");
    let mut bytes = *record.signature.as_bytes();
    // The first index byte of polynomial `kappa` is its first hint position.
    let counts = &bytes[SIGNATURE_BYTES - K..];
    let first_index = if kappa == 0 {
        0
    } else {
        usize::from(counts[kappa - 1])
    };
    let offset = SIGNATURE_BYTES - HINT_BYTES + first_index;
    assert_eq!(usize::from(bytes[offset]), j);
    bytes[offset] = if j == 0 { 1 } else { j as u8 - 1 };
    let Ok(signature) = SignatureBytes::parse(&bytes) else {
        return;
    };
    assert_eq!(
        exact_witness(&record.public_key, &record.message, &signature),
        Err(Error::Challenge)
    );
    assert!(!wrapper_verifies(
        record.public_key.as_bytes(),
        &record.message,
        &bytes
    ));
}

#[test]
fn wrong_message_or_key_is_refused() {
    let batch = records(2, 5);
    let (first, second) = (&batch[0], &batch[1]);
    assert_eq!(
        exact_witness(&first.public_key, &second.message, &first.signature),
        Err(Error::Challenge)
    );
    assert_eq!(
        exact_witness(&second.public_key, &first.message, &first.signature),
        Err(Error::Challenge)
    );
}

#[test]
fn hint_padding_tamper_is_refused_at_parse() {
    let record = &records(1, 6)[0];
    let mut bytes = *record.signature.as_bytes();
    // The last index slot is padding unless the hint has exactly omega ones.
    let counts = &bytes[SIGNATURE_BYTES - K..];
    assert!(
        usize::from(counts[K - 1]) < OMEGA,
        "fixture hint has full weight"
    );
    bytes[SIGNATURE_BYTES - K - 1] = 1;
    assert!(matches!(SignatureBytes::parse(&bytes), Err(Error::Hint(_))));
    assert!(!wrapper_verifies(
        record.public_key.as_bytes(),
        &record.message,
        &bytes
    ));
}

#[test]
fn digit_tables_hold_the_batch_and_pad_with_the_padded_witness() {
    let batch = records(3, 7);
    let witnesses: Vec<Witness> = batch.iter().map(|r| derive(r).1).collect();
    let tables = digit_tables(&witnesses);
    assert_eq!(tables.len(), SOURCE_COUNT);
    assert!(tables.iter().all(|table| table.len() == 4 * N));
    assert!(tables
        .iter()
        .flatten()
        .all(|digit| (-8..=7).contains(digit)));

    let padded = Witness::padded();
    for family in Family::ALL {
        for poly in 0..family.polys() {
            for (record, witness) in witnesses.iter().chain([&padded]).enumerate() {
                for (j, &expected) in witness.values(family, poly).iter().enumerate() {
                    assert_eq!(
                        table_value(&tables, family, poly, record * N + j),
                        expected,
                        "{family} {poly} record {record} j {j}"
                    );
                }
            }
        }
    }
    // Every record's `Sigma` cells past the first hold digits 0, and the
    // first decodes to its slack.
    for (index, table) in tables.iter().enumerate() {
        if source(index).family == Family::Sigma {
            for record in 0..4 {
                assert!(table[record * N + 1..(record + 1) * N]
                    .iter()
                    .all(|&digit| digit == 0));
            }
        }
    }
    for (record, witness) in witnesses.iter().enumerate() {
        assert_eq!(
            table_value(&tables, Family::Sigma, 0, record * N),
            witness.sigma
        );
        for m in 0..L {
            for j in 0..N {
                let cell = record * N + j;
                assert_eq!(
                    table_value(&tables, Family::Z, m, cell)
                        + table_value(&tables, Family::Zbar, m, cell),
                    0
                );
            }
        }
    }
    assert_eq!(table_value(&tables, Family::Sigma, 0, 3 * N), OMEGA_I32);
}

/// The `z` of accepted norm whose signs follow the first row of `A`: it puts
/// coefficient 0 of that row of `A z` at `Z_B` times the row's absolute sum.
fn sign_aligned_z(decoded: &DecodedPublicKey) -> [[i32; N]; L] {
    // Coefficient 0 of the negacyclic product `a z` is
    // `a_0 z_0 - sum_{i >= 1} a_i z_{n - i}`.
    let mut z = [[0_i32; N]; L];
    for (z, a) in z.iter_mut().zip(&decoded.a[0]) {
        z[0] = Z_B * a[0].signum();
        for i in 1..N {
            z[N - i] = -Z_B * a[i].signum();
        }
    }
    z
}

/// Why the `V` window covers the worst case and not the honest range: the
/// arithmetic of a sign-aligned `z` on an honest key's matrix. This test
/// builds no signature; `accepted_signature_with_a_sign_aligned_z_has_a_witness`
/// shows that FIPS 204 accepts one with this `z`. Honest signatures stay
/// near `2^24`.
#[test]
fn sign_aligned_z_reaches_the_quotient_the_window_must_hold() {
    let record = &records(1, 10)[0];
    let decoded = decode_public(&record.public_key);
    let z = sign_aligned_z(&decoded);
    let az: i64 = decoded.a[0]
        .iter()
        .zip(&z)
        .map(|(a, z)| naive_product(a, z)[0])
        .sum();
    let v = az / i64::from(Q);
    eprintln!(
        "{NAME}: sign-aligned |v| = {v} (at least 2^{}), worst case {V_WORST_CASE}",
        v.ilog2()
    );
    let worst = i64::try_from(V_WORST_CASE).expect("below 2^31");
    assert!(v <= worst);
    assert!(Family::V.contains(v) && Family::V.contains(-v));
    assert!(Family::V.contains(worst) && Family::V.contains(-worst));
    // Far above anything an honest signature produces.
    assert!(v > 1 << 24);
    if NAME == "ML-DSA-65" {
        // Above the seven-digit window `2^27 - 1`: the eighth digit is needed.
        assert!(v > (1 << 27) - 1);
    }
}

/// The extreme-quotient fixture is a signature FIPS 204 accepts: the wrapper
/// accepts it. Its witness exists, satisfies (4.1) against the independent
/// product, carries the sign-aligned `z`, and for ML-DSA-65 holds a quotient
/// that needs the eighth digit of the `V` window.
#[test]
fn accepted_signature_with_a_sign_aligned_z_has_a_witness() {
    let (public_key, message, signature) = extreme_quotient_record(10);
    let public_key = PublicKeyBytes::parse(&public_key).unwrap();
    let message = message.as_slice();
    let decoded = decode_public(&public_key);
    assert!(decoded.t1_2d.iter().flatten().all(|&t| t == 0));

    // The independent verifier accepts it.
    assert!(wrapper_verifies(public_key.as_bytes(), message, &signature));

    let signature = SignatureBytes::parse(&signature).unwrap();
    let witness = exact_witness(&public_key, message, &signature).expect("accepted signature");
    assert_eq!(witness.z.as_slice(), sign_aligned_z(&decoded).concat());
    let targets = verifier_targets(&public_key, message, &witness.w1_bytes);
    check_witness(&decoded, &targets.t, &witness.w1_bytes, &witness).unwrap();
    assert_eq!(targets.c_tilde, *signature.c_tilde());
    for (kappa, sum) in relation_sum(&decoded, &witness).into_iter().enumerate() {
        for (j, &s) in sum.iter().enumerate() {
            assert_eq!(s, i64::from(targets.t[kappa][j]), "kappa {kappa}, j {j}");
        }
    }
    assert_eq!(max_abs(&witness.z), Z_B);
    assert_eq!(witness.hint_weight(), 0);

    let v = i64::from(witness.v[0].abs());
    eprintln!(
        "{NAME}: accepted signature with |v| = {v} (at least 2^{})",
        v.ilog2()
    );
    assert!(Family::V.contains(v) && Family::V.contains(-v));
    assert!(v > 1 << 24);
    if NAME == "ML-DSA-65" {
        assert!(v > (1 << 27) - 1);
    }
}
