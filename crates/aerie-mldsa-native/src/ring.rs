//! `Z_q[X]/(X^256 + 1)` for ML-DSA-65: the NTT pair of FIPS 204 Algorithms
//! 41 and 42, `ExpandA` (Algorithm 32), and the integer negacyclic product
//! the ring relation (4.1) is stated over.
//!
//! Residues are `i32` in `[0, q)`. Products go through `i64`, which holds
//! `q^2 < 2^46` and the 1,280-term integer sums of (4.1), below `2^52`.

use super::{
    hash::shake128,
    params::{K, L, N, Q},
};
use sha3_legacy::digest::XofReader;

/// One ring element, coefficient order.
pub type Poly = [i32; N];
/// A vector of `k` ring elements.
pub type PolyVecK = [Poly; K];
/// A vector of `l` ring elements.
pub type PolyVecL = [Poly; L];
/// The `k x l` matrix `A`, row major.
pub type Matrix = [PolyVecL; K];

const Q64: i64 = Q as i64;
/// `zeta = 1753`, a primitive 512th root of unity modulo `q`.
const ZETA: i32 = 1_753;

/// `a * b mod q` for residues in `[0, q)`.
const fn mul_mod(a: i32, b: i32) -> i32 {
    ((a as i64 * b as i64) % Q64) as i32
}

const fn add_mod(a: i32, b: i32) -> i32 {
    let sum = a + b;
    if sum >= Q {
        sum - Q
    } else {
        sum
    }
}

const fn sub_mod(a: i32, b: i32) -> i32 {
    let difference = a - b;
    if difference < 0 {
        difference + Q
    } else {
        difference
    }
}

const fn pow_mod(base: i32, mut exponent: u32) -> i32 {
    let mut acc = 1;
    let mut base = base;
    while exponent > 0 {
        if exponent & 1 == 1 {
            acc = mul_mod(acc, base);
        }
        base = mul_mod(base, base);
        exponent >>= 1;
    }
    acc
}

/// `ZETAS[m] = zeta^brv8(m) mod q`, indexed by both NTT directions.
/// Entry 0 is unused.
const ZETAS: [i32; N] = {
    let mut table = [0; N];
    let mut m = 0;
    while m < N {
        table[m] = pow_mod(ZETA, (m as u8).reverse_bits() as u32);
        m += 1;
    }
    table
};

/// The ring degree as a residue, for the `256^-1` scaling of Algorithm 42.
const DEGREE: i32 = 256;
/// `256^-1 mod q`.
const N_INV: i32 = pow_mod(DEGREE, (Q - 2) as u32);

const _: () = assert!(DEGREE as usize == N);
const _: () = assert!(mul_mod(N_INV, DEGREE) == 1);
const _: () = assert!(pow_mod(ZETA, 256) == Q - 1);

/// Reduce an integer into `[0, q)`.
#[must_use]
pub const fn reduce(x: i64) -> i32 {
    x.rem_euclid(Q64) as i32
}

/// Center a residue of `[0, q)` into `[-(q-1)/2, (q-1)/2]`.
#[must_use]
pub const fn center(x: i32) -> i32 {
    if x > (Q - 1) / 2 {
        x - Q
    } else {
        x
    }
}

/// Center every coefficient of a residue polynomial.
#[must_use]
pub fn center_poly(a: &Poly) -> Poly {
    a.map(center)
}

/// Residues in `[0, q)` of a polynomial with signed coefficients.
#[must_use]
pub fn residues(a: &Poly) -> Poly {
    a.map(|x| reduce(i64::from(x)))
}

/// FIPS 204 Algorithm 41, `NTT`.
#[must_use]
pub fn ntt(w: &Poly) -> Poly {
    let mut w = *w;
    let mut m = 0;
    let mut len = N / 2;
    while len >= 1 {
        for start in (0..N).step_by(2 * len) {
            m += 1;
            let zeta = ZETAS[m];
            let (low, high) = w[start..start + 2 * len].split_at_mut(len);
            for (a, b) in low.iter_mut().zip(high.iter_mut()) {
                let t = mul_mod(zeta, *b);
                *b = sub_mod(*a, t);
                *a = add_mod(*a, t);
            }
        }
        len /= 2;
    }
    w
}

/// FIPS 204 Algorithm 42, `NTT^-1`, including the `256^-1` scaling.
#[must_use]
pub fn intt(w_hat: &Poly) -> Poly {
    let mut w = *w_hat;
    let mut m = N;
    let mut len = 1;
    while len < N {
        for start in (0..N).step_by(2 * len) {
            m -= 1;
            // Every table entry is a nonzero residue, so `q - zeta` is `-zeta mod q`.
            let zeta = Q - ZETAS[m];
            let (low, high) = w[start..start + 2 * len].split_at_mut(len);
            for (a, b) in low.iter_mut().zip(high.iter_mut()) {
                let t = *a;
                *a = add_mod(t, *b);
                *b = mul_mod(zeta, sub_mod(t, *b));
            }
        }
        len *= 2;
    }
    w.map(|x| mul_mod(x, N_INV))
}

/// FIPS 204 Algorithm 45, `MultiplyNTT`.
#[must_use]
pub fn pointwise(a_hat: &Poly, b_hat: &Poly) -> Poly {
    core::array::from_fn(|i| mul_mod(a_hat[i], b_hat[i]))
}

/// FIPS 204 Algorithm 32, `ExpandA`: `A_hat` from `rho`, in the NTT domain.
#[must_use]
pub fn expand_a(rho: &[u8; 32]) -> Matrix {
    core::array::from_fn(|r| core::array::from_fn(|s| rej_ntt_poly(rho, s as u8, r as u8)))
}

/// FIPS 204 Algorithm 30, `RejNTTPoly`, on `rho || s || r` (column before row).
fn rej_ntt_poly(rho: &[u8; 32], s: u8, r: u8) -> Poly {
    let mut reader = shake128(&[rho, &[s, r]]);
    let mut out = [0; N];
    let mut filled = 0;
    let mut bytes = [0_u8; 3];
    while filled < N {
        reader.read(&mut bytes);
        if let Some(coefficient) = coeff_from_three_bytes(bytes) {
            out[filled] = coefficient;
            filled += 1;
        }
    }
    out
}

/// FIPS 204 Algorithm 14, `CoeffFromThreeBytes`.
fn coeff_from_three_bytes(bytes: [u8; 3]) -> Option<i32> {
    let z = (i32::from(bytes[2] & 0x7f) << 16) | (i32::from(bytes[1]) << 8) | i32::from(bytes[0]);
    (z < Q).then_some(z)
}

/// Accumulate the integer negacyclic product `a * b` into `acc`.
///
/// No reduction happens: with `|a| <= (q-1)/2` and `|b| <= Z_B < 2^19`,
/// `l = 5` of these per output coefficient stay below `2^52`, which is what
/// (4.1) needs to define `v` over the integers.
pub fn negacyclic_mul_acc(acc: &mut [i64; N], a: &Poly, b: &Poly) {
    for (i, &a_i) in a.iter().enumerate() {
        let a_i = i64::from(a_i);
        let (head, tail) = b.split_at(N - i);
        for (slot, &b_j) in acc[i..].iter_mut().zip(head) {
            *slot += a_i * i64::from(b_j);
        }
        for (slot, &b_j) in acc[..i].iter_mut().zip(tail) {
            *slot -= a_i * i64::from(b_j);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::hash::shake256;
    use super::*;

    fn random_poly(label: &[u8]) -> Poly {
        let mut reader = shake256(&[b"aerie-mldsa-native/ring-test", label]);
        let mut bytes = [0_u8; 4];
        core::array::from_fn(|_| {
            reader.read(&mut bytes);
            reduce(i64::from(u32::from_le_bytes(bytes)))
        })
    }

    /// Schoolbook negacyclic product modulo `q`, the independent oracle.
    fn schoolbook(a: &Poly, b: &Poly) -> Poly {
        let mut acc = [0_i64; N];
        negacyclic_mul_acc(&mut acc, a, b);
        acc.map(reduce)
    }

    #[test]
    fn ntt_multiplication_matches_schoolbook() {
        let a = random_poly(b"a");
        let b = random_poly(b"b");
        let product = intt(&pointwise(&ntt(&a), &ntt(&b)));
        assert_eq!(product, schoolbook(&a, &b));
    }

    #[test]
    fn intt_inverts_ntt() {
        let a = random_poly(b"c");
        assert_eq!(intt(&ntt(&a)), a);
        assert_eq!(ntt(&intt(&a)), a);
    }

    /// Values of `1753^brv8(m) mod q` from an independent bignum, plus the
    /// pq-crystals reference `zetas[1] = 25847` in Montgomery form (`R = 2^32`).
    #[test]
    fn zeta_table_known_answers() {
        assert_eq!(ZETAS[0], 1);
        assert_eq!(ZETAS[1], 4_808_194);
        assert_eq!(ZETAS[2], 3_765_607);
        assert_eq!(ZETAS[3], 3_761_513);
        assert_eq!(ZETAS[100], 3_482_206);
        assert_eq!(ZETAS[128], ZETA);
        assert_eq!(ZETAS[255], 7_648_983);
        let r_inverse = pow_mod(reduce(1 << 32), (Q - 2) as u32);
        assert_eq!(mul_mod(25_847, r_inverse), ZETAS[1]);
        assert_eq!(N_INV, 8_347_681);
    }

    #[test]
    fn expand_a_is_deterministic_and_in_range() {
        let rho = [0x42; 32];
        let first = expand_a(&rho);
        assert_eq!(first, expand_a(&rho));
        assert!(first
            .iter()
            .flatten()
            .flatten()
            .all(|&c| (0..Q).contains(&c)));
        // Column before row in the SHAKE input: swapping gives a different entry.
        assert_ne!(first[0][1], first[1][0]);
    }

    #[test]
    fn center_and_reduce_are_inverse_on_residues() {
        for x in [0, 1, (Q - 1) / 2, (Q + 1) / 2, Q - 1] {
            let c = center(x);
            assert!(c.abs() <= (Q - 1) / 2);
            assert_eq!(reduce(i64::from(c)), x);
        }
    }
}
