//! The SHAKE derivations of FIPS 204 Algorithm 3 and `SampleInBall`
//! (Algorithm 29).
//!
//! The context string is fixed to the empty string, so `mu` hashes
//! `tr || 0x00 || 0x00 || m`: the same framing the wrapper signs with.

use super::{
    params::{C_TILDE_BYTES, N, TAU, TR_BYTES, W1_BYTES},
    ring::Poly,
};
use sha3_legacy::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake128, Shake128Reader, Shake256, Shake256Reader,
};

/// SHAKE128 over the concatenation of `parts`, ready to squeeze.
#[must_use]
pub fn shake128(parts: &[&[u8]]) -> Shake128Reader {
    let mut hasher = Shake128::default();
    for part in parts {
        hasher.update(part);
    }
    hasher.finalize_xof()
}

/// SHAKE256 over the concatenation of `parts`, ready to squeeze.
#[must_use]
pub fn shake256(parts: &[&[u8]]) -> Shake256Reader {
    let mut hasher = Shake256::default();
    for part in parts {
        hasher.update(part);
    }
    hasher.finalize_xof()
}

fn shake256_array<const OUT: usize>(parts: &[&[u8]]) -> [u8; OUT] {
    let mut out = [0; OUT];
    shake256(parts).read(&mut out);
    out
}

/// `tr = SHAKE256(pk, 64)`.
#[must_use]
pub fn public_key_hash(public_key: &[u8]) -> [u8; TR_BYTES] {
    shake256_array(&[public_key])
}

/// `mu = SHAKE256(tr || 0x00 || 0x00 || m, 64)`, the message representative
/// under the empty context.
#[must_use]
pub fn message_representative(tr: &[u8; TR_BYTES], message: &[u8]) -> [u8; TR_BYTES] {
    shake256_array(&[tr, &[0, 0], message])
}

/// `mu` straight from the public key bytes and the message.
#[must_use]
pub fn compute_mu(public_key: &[u8], message: &[u8]) -> [u8; TR_BYTES] {
    message_representative(&public_key_hash(public_key), message)
}

/// `c_tilde = SHAKE256(mu || w1Encode(w1), 48)`.
#[must_use]
pub fn challenge_hash(mu: &[u8; TR_BYTES], w1_bytes: &[u8; W1_BYTES]) -> [u8; C_TILDE_BYTES] {
    shake256_array(&[mu, w1_bytes])
}

/// FIPS 204 Algorithm 29, `SampleInBall`: `tau` coefficients in `{-1, 1}`,
/// the rest zero, from the first eight squeezed bytes of signs and a
/// rejection-sampled Fisher-Yates walk over the remaining stream.
#[must_use]
pub fn sample_in_ball(c_tilde: &[u8; C_TILDE_BYTES]) -> Poly {
    let mut reader = shake256(&[c_tilde]);
    let mut signs = [0_u8; 8];
    reader.read(&mut signs);
    let mut c = [0; N];
    let mut byte = [0_u8; 1];
    for i in N - TAU..N {
        let j = loop {
            reader.read(&mut byte);
            if usize::from(byte[0]) <= i {
                break usize::from(byte[0]);
            }
        };
        c[i] = c[j];
        let bit = i + TAU - N;
        c[j] = if (signs[bit / 8] >> (bit % 8)) & 1 == 1 {
            -1
        } else {
            1
        };
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sample_in_ball_has_weight_tau_and_signs() {
        for seed in 0_u8..8 {
            let c = sample_in_ball(&[seed; C_TILDE_BYTES]);
            assert_eq!(c.iter().filter(|&&x| x != 0).count(), TAU);
            assert!(c.iter().all(|&x| x.abs() <= 1));
            assert_eq!(c, sample_in_ball(&[seed; C_TILDE_BYTES]));
        }
    }

    #[test]
    fn mu_depends_on_key_and_message() {
        let mu = compute_mu(b"pk", b"m");
        assert_ne!(mu, compute_mu(b"pk", b"n"));
        assert_ne!(mu, compute_mu(b"pl", b"m"));
        assert_eq!(mu, message_representative(&public_key_hash(b"pk"), b"m"));
    }
}
