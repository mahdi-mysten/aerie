//! Honest ML-DSA fixtures from the Mysten `mldsa-native` wrapper, and one
//! accepted signature no honest signer produces.
//!
//! Key seeds and the hedging randomness come from a seeded SHAKE256 stream,
//! so a batch reproduces exactly. That makes the keys benchmark material,
//! never key material; they must stay in tests and benchmarks.

use super::{
    codec::{high_bits, PublicKeyBytes, W1Bytes},
    hash::{challenge_hash, compute_mu, shake256},
    params::{
        C_TILDE_BYTES, GAMMA1, K, L, N, NAME, PUBLIC_KEY_BYTES, Q, RHO_BYTES, SIGNATURE_BYTES, Z_B,
        Z_BITS, Z_POLY_BYTES,
    },
    relation::decode_public,
    wrapper::{Signature, SigningKeySeed, VerifyingKey, PUBLIC_KEY_LENGTH, SIGNATURE_LENGTH},
};
use mysten_mldsa_native_rs::{RND_LENGTH, SEED_LENGTH};
use sha3_legacy::digest::XofReader;

const _: () = assert!(PUBLIC_KEY_LENGTH == PUBLIC_KEY_BYTES);
const _: () = assert!(SIGNATURE_LENGTH == SIGNATURE_BYTES);

/// The protocol fixes the empty context; fixtures sign under it.
const EMPTY_CONTEXT: &[u8] = b"";

/// `(public key, message, signature)` of one honest record.
pub type HonestRecord = ([u8; PUBLIC_KEY_BYTES], Vec<u8>, [u8; SIGNATURE_BYTES]);

/// `count` records with distinct seeded keys, distinct messages and hedged
/// signatures under a seeded `rnd`.
#[must_use]
pub fn honest_records(count: usize, seed: u64) -> Vec<HonestRecord> {
    (0..count as u64)
        .map(|index| honest_record(seed, index))
        .collect()
}

/// Record `index` of the batch keyed by `seed`.
#[must_use]
pub fn honest_record(seed: u64, index: u64) -> HonestRecord {
    let mut stream = shake256(&[
        b"aerie/mldsa/honest-fixture/v0",
        &seed.to_le_bytes(),
        &index.to_le_bytes(),
    ]);
    let mut key_seed = [0; SEED_LENGTH];
    stream.read(&mut key_seed);
    let mut rnd = [0; RND_LENGTH];
    stream.read(&mut rnd);
    let message = format!("Aerie {NAME} honest fixture record {index} of seed {seed}").into_bytes();
    let (signing_key, verifying_key) = SigningKeySeed::from(key_seed).expand();
    let signature = signing_key
        .sign(&message, EMPTY_CONTEXT, &rnd)
        .expect("the empty context is within bounds");
    (*verifying_key.as_bytes(), message, *signature.as_bytes())
}

/// A record FIPS 204 accepts whose quotient `v` lies far outside the honest
/// range: beyond `2^24` and, for ML-DSA-65, beyond the seven digits that
/// cover honest signatures.
///
/// `pkDecode` accepts every `t1`, and under a key with `t1 = 0` the verifier
/// computes `w'_approx = A z`. So every `z` of accepted norm, with no hint and
/// `c_tilde = H(mu || w1Encode(HighBits(A z)))`, is an accepted signature.
/// This one aims `z` along the first row of `A = ExpandA(rho)`, with `rho`
/// taken from the honest key of `seed`: coefficient 0 of that row of `A z`
/// is `Z_B` times the row's absolute sum. Whoever registers such a key can
/// produce it, so the aggregate must be able to carry it.
#[must_use]
pub fn extreme_quotient_record(seed: u64) -> HonestRecord {
    let mut public_key = [0_u8; PUBLIC_KEY_BYTES];
    public_key[..RHO_BYTES].copy_from_slice(&honest_record(seed, 0).0[..RHO_BYTES]);
    let decoded = decode_public(&PublicKeyBytes::from(public_key));
    let message = format!("Aerie {NAME} extreme quotient fixture of seed {seed}").into_bytes();

    // Coefficient 0 of the negacyclic product `a z` is
    // `a_0 z_0 - sum_{i >= 1} a_i z_{n - i}`.
    let mut z = [[0_i32; N]; L];
    for (z, a) in z.iter_mut().zip(&decoded.a[0]) {
        z[0] = Z_B * a[0].signum();
        for i in 1..N {
            z[N - i] = -Z_B * a[i].signum();
        }
    }
    let mut w1 = [[0_i32; N]; K];
    for (w1, row) in w1.iter_mut().zip(&decoded.a) {
        let mut w = [0_i64; N];
        for (a, z) in row.iter().zip(&z) {
            for i in 0..N {
                for j in 0..N {
                    let term = i64::from(a[i]) * i64::from(z[j]);
                    if i + j < N {
                        w[i + j] += term;
                    } else {
                        w[i + j - N] -= term;
                    }
                }
            }
        }
        for (w1, w) in w1.iter_mut().zip(w) {
            let reduced = i32::try_from(w.rem_euclid(i64::from(Q))).expect("below q");
            *w1 = high_bits(reduced);
        }
    }
    let mu = compute_mu(&public_key, &message);
    let c_tilde = challenge_hash(&mu, W1Bytes::encode(&w1).as_bytes());

    // sigEncode: `c_tilde`, then `gamma1 - z` in `Z_BITS` bits per coefficient,
    // little-endian, then the encoding of an empty hint, which is all zero.
    let mut signature = [0_u8; SIGNATURE_BYTES];
    signature[..C_TILDE_BYTES].copy_from_slice(&c_tilde);
    let mut bytes = signature[C_TILDE_BYTES..C_TILDE_BYTES + L * Z_POLY_BYTES].iter_mut();
    for z in &z {
        let (mut window, mut bits) = (0_u64, 0);
        for &coefficient in z {
            window |= u64::try_from(GAMMA1 - coefficient).expect("below 2 * gamma1") << bits;
            bits += Z_BITS;
            while bits >= 8 {
                *bytes.next().expect("Z_POLY_BYTES per polynomial") = window.to_le_bytes()[0];
                window >>= 8;
                bits -= 8;
            }
        }
    }
    (public_key, message, signature)
}

/// FIPS 204 Algorithm 3 through the wrapper, the oracle of the differential
/// tests.
#[must_use]
pub fn wrapper_verifies(public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    match (
        VerifyingKey::from_bytes(public_key),
        Signature::from_bytes(signature),
    ) {
        (Ok(verifying_key), Ok(signature)) => verifying_key
            .verify(message, EMPTY_CONTEXT, &signature)
            .is_ok(),
        _ => false,
    }
}
