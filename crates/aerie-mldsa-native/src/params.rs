//! Parameters of one ML-DSA parameter set (FIPS 204 Table 1) with the byte
//! lengths and bounds they fix.
//!
//! This module is compiled once per parameter set. The `set` module of the
//! instantiating root (`mldsa44`, `mldsa65`) supplies the row of Table 1;
//! everything else is derived here, so the two sets cannot drift apart.
//! `specs/mldsa.md` Section 2 lists the same values with the derived bounds
//! the exact statement uses.

use super::set;

pub use set::{C_TILDE_BYTES, ETA, GAMMA1_BITS, K, L, NAME, PARAMETER_SET, V_DIGITS};

/// Prime modulus `q = 2^23 - 2^13 + 1`.
pub const Q: i32 = 8_380_417;
/// Ring degree `n`.
pub const N: usize = 256;
/// Dropped bits of `t`; the public key carries `t1 = (t + 2^(D-1)) >> D`.
pub const D: u32 = 13;
/// Hamming weight of the challenge polynomial.
pub const TAU: usize = set::TAU as usize;
/// Masking range `gamma1`, a power of two.
pub const GAMMA1: i32 = 1 << GAMMA1_BITS;
/// Low-order rounding range `gamma2`.
pub const GAMMA2: i32 = (Q - 1) / set::GAMMA2_DIVISOR;
/// `beta = tau * eta`.
pub const BETA: i32 = set::TAU * ETA;
/// Maximum number of ones in the hint.
pub const OMEGA: usize = set::OMEGA as usize;
/// `omega` in the type of the slack `sigma = omega - weight(h)`.
pub const OMEGA_I32: i32 = set::OMEGA;

/// `2 gamma2`, the step between consecutive `w1` values of `Decompose`.
pub const TWO_GAMMA2: i32 = 2 * GAMMA2;
/// `m = (q - 1) / (2 gamma2)`, the number of `w1` values: `UseHint` works
/// modulo `m`, and `q - 1 = m * 2 gamma2` is where the top residue class of
/// (2.2) comes from.
pub const W1_VALUES: i32 = (Q - 1) / TWO_GAMMA2;
/// Bits of one packed `w1` coefficient, `bitlen(m - 1)`.
pub const W1_BITS: usize = (32 - (W1_VALUES - 1).leading_zeros()) as usize;
/// Bits of one packed `z` coefficient, `bitlen(2 gamma1 - 1)`.
pub const Z_BITS: usize = GAMMA1_BITS as usize + 1;

/// Bytes of the public seed `rho`.
pub const RHO_BYTES: usize = 32;
/// Bytes of `tr = SHAKE256(pk, 64)` and of `mu`.
pub const TR_BYTES: usize = 64;
/// Bytes of one 10-bit packed `t1` polynomial.
pub const T1_POLY_BYTES: usize = N * 10 / 8;
/// Bytes of one packed `z` polynomial.
pub const Z_POLY_BYTES: usize = N * Z_BITS / 8;
/// Bytes of one packed `w1` polynomial.
pub const W1_POLY_BYTES: usize = N * W1_BITS / 8;
/// Bytes of the hint block: `omega` indices and `k` cumulative counts.
pub const HINT_BYTES: usize = OMEGA + K;

/// `rho || t1`.
pub const PUBLIC_KEY_BYTES: usize = RHO_BYTES + K * T1_POLY_BYTES;
/// `c_tilde || z || h`.
pub const SIGNATURE_BYTES: usize = C_TILDE_BYTES + L * Z_POLY_BYTES + HINT_BYTES;
/// `w1Encode(w1)`.
pub const W1_BYTES: usize = K * W1_POLY_BYTES;
/// Bits of one pair of `w1` fields on the aggregate wire: the pair `(a, b)`
/// travels as the integer `a + m b < m^2`. For `m = 16` this is the byte
/// `w1Encode` already writes; for `m = 44` it is 11 bits in place of 12.
pub const W1_PAIR_BITS: usize = (32 - (W1_VALUES * W1_VALUES - 1).leading_zeros()) as usize;
/// Bytes of one polynomial of `w1` on the aggregate wire.
pub const W1_WIRE_POLY_BYTES: usize = (N / 2) * W1_PAIR_BITS / 8;
/// Bytes of one record's `w1` on the aggregate wire.
pub const W1_WIRE_BYTES: usize = K * W1_WIRE_POLY_BYTES;

/// FIPS 204 Algorithm 3 rejects `|z|_inf >= gamma1 - beta`.
pub const Z_INFINITY_BOUND: i32 = GAMMA1 - BETA;
/// `Z_B = gamma1 - beta - 1`, the largest `|z|` coefficient Algorithm 3
/// accepts; the `Z` and `Zbar` windows of Section 3 start at `-Z_B`.
pub const Z_B: i32 = Z_INFINITY_BOUND - 1;
/// Largest `|u|` an accepted coefficient produces: the intervals (2.2) span
/// `[-2 gamma2, 2 gamma2 + 1]`.
pub const U_INFINITY_BOUND: i32 = TWO_GAMMA2 + 1;

const _: () = assert!(set::TAU > 0 && set::OMEGA > 0);
const _: () = assert!(W1_VALUES * TWO_GAMMA2 == Q - 1);
const _: () = assert!((N * W1_BITS).is_multiple_of(8) && (N * Z_BITS).is_multiple_of(8));
const _: () = assert!(((N / 2) * W1_PAIR_BITS).is_multiple_of(8) && W1_WIRE_BYTES <= W1_BYTES);
// The hint block stores coefficient indices and cumulative counts as bytes.
const _: () = assert!(OMEGA <= 255);
// `t1 * 2^D` never reaches `q`, so the scaled key polynomial is a residue as is.
const _: () = assert!((1023 << D) < Q);
