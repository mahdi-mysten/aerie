//! The verifier's side of the public weights `W_m` of Section 5, of the
//! public class tables (4.0) and of the input claims of the relation
//! instances.
//!
//! The verifier evaluates `W_m(r)` through the carry trie of `falcon.md`
//! (8.8)-(8.10), generalised from degree 512 and 1024 `i16` keys to degree
//! 256 `i32` entries in the extension field, without materializing anything
//! of size `n N*`. The prover materializes the same tables in
//! `aerie-prover`'s `mldsa/weights.rs`.
//!
//! The class tables `Lambda1, Lambda2, Delta1, Delta2` are products of
//! `eq(tau_ring, x)` with affine functions of the public indicators
//! `e, e_top`. The verifier evaluates their multilinear extensions from the
//! three sums per `kappa` of Section 4, `E`, `Etilde(r)` and `Etilde_top(r)`,
//! since the extension of a product table is not the product of extensions.

use super::native::{
    digits::Family,
    params::{GAMMA2, K, L, N, OMEGA_I32},
};
use aerie_falcon::protocol::ring::delayed_base_inner_product;
use jolt_field::{Field as _, One as _, Ring as _, Zero as _};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

use super::stage3::RelationClaims;
use super::statement::DerivedRecord;
use super::COEFFICIENT_VARS;
use aerie_falcon::protocol::algebra::eq_table;
use aerie_falcon::substrate::OpeningField as E;

/// `Lambda_a` of (8.8) for every `a < n`, by the carry trie (8.9)-(8.10):
/// `l` is the kernel's equality point, `n` the evaluation point. The two
/// states per prefix track the carry of `a + j`; the second carries the
/// negacyclic sign.
#[must_use]
pub fn lambda_values(l: &[E], n: &[E]) -> Vec<E> {
    debug_assert_eq!(l.len(), n.len());
    let mut states = vec![[E::zero(); 2]; 1 << l.len()];
    states[0] = [E::one(), E::zero()];
    let mut width = 1;
    for (&n_t, &l_t) in n.iter().zip(l) {
        let p = n_t * l_t;
        let g = E::one() - n_t - l_t + p + p;
        let l_only = l_t - p;
        let n_only = n_t - p;
        let (parents, children) = states.split_at_mut(width);
        for prefix in 0..width {
            let [d0, d1] = parents[prefix];
            children[prefix] = [l_only * d0, n_only * d0 + g * d1];
            parents[prefix] = [g * d0 + l_only * d1, n_only * d1];
        }
        width *= 2;
    }
    states.into_iter().map(|[d0, d1]| d0 - d1).collect()
}

/// `eq(left, i) eq(right, i)` for every row `i`, without either full table.
fn joint_eq_table(left: &[E], right: &[E]) -> Vec<E> {
    debug_assert_eq!(left.len(), right.len());
    let mut weights = vec![E::one()];
    for (&a, &b) in left.iter().zip(right) {
        let high = a * b;
        let low = E::one() - a - b + high;
        let mut next = Vec::with_capacity(2 * weights.len());
        next.extend(weights.iter().map(|&weight| weight * low));
        next.extend(weights.iter().map(|&weight| weight * high));
        weights = next;
    }
    weights
}

/// `W_m(point)` for every `m` from the public keys alone, `O(k l n N)`.
#[must_use]
pub fn weights_at(derived: &[DerivedRecord], psi: &[E; K], tau_ring: &[E], point: &[E]) -> [E; L] {
    debug_assert_eq!(tau_ring.len(), point.len());
    let (tau_coef, tau_sig) = tau_ring.split_at(COEFFICIENT_VARS);
    let (point_coef, point_sig) = point.split_at(COEFFICIENT_VARS);
    let lambdas = lambda_values(tau_coef, point_coef);
    let rows = joint_eq_table(tau_sig, point_sig);
    let record = |(index, record): (usize, &DerivedRecord)| -> [E; L] {
        core::array::from_fn(|m| {
            let inner = record
                .public
                .a
                .iter()
                .zip(psi)
                .fold(E::zero(), |sum, (row, &psi)| {
                    sum + psi * delayed_base_inner_product(&row[m], &lambdas)
                });
            rows[index] * inner
        })
    };
    let add = |mut left: [E; L], right: [E; L]| {
        for (left, right) in left.iter_mut().zip(right) {
            *left += right;
        }
        left
    };
    #[cfg(feature = "parallel")]
    {
        derived
            .par_iter()
            .enumerate()
            .map(record)
            .reduce(|| [E::zero(); L], add)
    }
    #[cfg(not(feature = "parallel"))]
    {
        derived
            .iter()
            .enumerate()
            .map(record)
            .fold([E::zero(); L], add)
    }
}

/// `sum_kappa psi_kappa T_kappa(tau_ring)`: the target side of (4.1).
#[must_use]
pub fn target_claim(derived: &[DerivedRecord], psi: &[E; K], tau_ring: &[E]) -> E {
    let (tau_coef, tau_sig) = tau_ring.split_at(COEFFICIENT_VARS);
    let coefficient_weights = eq_table(tau_coef);
    let row_weights = eq_table(tau_sig);
    let record = |(index, record): (usize, &DerivedRecord)| {
        let inner = record
            .t
            .iter()
            .zip(psi)
            .fold(E::zero(), |sum, (row, &psi)| {
                sum + psi * delayed_base_inner_product(row, &coefficient_weights)
            });
        row_weights[index] * inner
    };
    #[cfg(feature = "parallel")]
    {
        derived
            .par_iter()
            .enumerate()
            .map(record)
            .reduce(E::zero, |left, right| left + right)
    }
    #[cfg(not(feature = "parallel"))]
    {
        derived
            .iter()
            .enumerate()
            .map(record)
            .fold(E::zero(), |sum, term| sum + term)
    }
}

/// The four public products (4.0) of one `kappa`: tables over the shared
/// domain on the prover's side, evaluations at a point on the verifier's.
#[derive(Clone, Debug, PartialEq)]
pub struct ClassProducts<T> {
    /// `eq(tau_ring, x) (3 gamma2 + 1 - e)/2`, the linear coefficient of `L(s)`.
    pub lambda1: T,
    /// `eq(tau_ring, x) (gamma2 + 1 - e)/2`, the quadratic coefficient of `L(s)`.
    pub lambda2: T,
    /// `eq(tau_ring, x) e_top/2`, the linear coefficient of `D(s)`.
    pub delta1: T,
    /// `eq(tau_ring, x) (-gamma2 - 1 + e + e_top/2)`, the quadratic coefficient of `D(s)`.
    pub delta2: T,
}

/// One half of the opening field. (2.3) carries halves that pair up to
/// integers at every integer `s`; in the field they are plain scalars.
#[must_use]
pub fn half() -> E {
    E::from_u64(2).inverse().expect("two is invertible")
}

/// The two indicator sums of every `kappa` against one weight table:
/// `sum_x weight(x) e_kappa(x)` and `sum_x weight(x) e_top_kappa(x)` over the
/// live records (padded records have zero indicators).
fn indicator_sums(
    derived: &[DerivedRecord],
    weight: impl Fn(usize) -> E + Sync,
) -> ([E; K], [E; K]) {
    let record = |(index, record): (usize, &DerivedRecord)| {
        let mut e = [E::zero(); K];
        let mut e_top = [E::zero(); K];
        for (cell, indicators) in record.indicators.iter().enumerate() {
            let kappa = cell / N;
            let weight = weight(index * N + cell % N);
            if indicators.e != 0 {
                e[kappa] += weight;
            }
            if indicators.e_top != 0 {
                e_top[kappa] += weight;
            }
        }
        (e, e_top)
    };
    let add = |(mut e, mut e_top): ([E; K], [E; K]), (right_e, right_e_top): ([E; K], [E; K])| {
        for (left, right) in e.iter_mut().zip(right_e) {
            *left += right;
        }
        for (left, right) in e_top.iter_mut().zip(right_e_top) {
            *left += right;
        }
        (e, e_top)
    };
    #[cfg(feature = "parallel")]
    {
        derived
            .par_iter()
            .enumerate()
            .map(record)
            .reduce(|| ([E::zero(); K], [E::zero(); K]), add)
    }
    #[cfg(not(feature = "parallel"))]
    {
        derived
            .iter()
            .enumerate()
            .map(record)
            .fold(([E::zero(); K], [E::zero(); K]), add)
    }
}

/// `E_kappa = sum_x eq(tau_ring, x) e_kappa(x)` of Section 4, from the
/// materialized `eq(tau_ring, x)`.
#[must_use]
pub fn class_sums(derived: &[DerivedRecord], eq_ring: &[E]) -> [E; K] {
    indicator_sums(derived, |cell| eq_ring[cell]).0
}

/// `Etilde_kappa(r)` and `Etilde_top_kappa(r)` of Section 4, from the
/// materialized `eq(tau_ring, x)` and `eq(r, x)`.
#[must_use]
pub fn class_sums_at(derived: &[DerivedRecord], eq_ring: &[E], eq_point: &[E]) -> ([E; K], [E; K]) {
    debug_assert_eq!(eq_ring.len(), eq_point.len());
    indicator_sums(derived, |cell| eq_ring[cell] * eq_point[cell])
}

/// The multilinear extensions of the product tables (4.0) at the point `r`
/// behind `eq_at = eq(tau_ring, r)`, `etilde = Etilde(r)` and
/// `etilde_top = Etilde_top(r)`: the constant part of each affine factor
/// multiplies `eq(tau_ring, r)`, the indicator parts are the sums.
#[must_use]
pub fn class_evaluations(eq_at: E, etilde: &[E; K], etilde_top: &[E; K]) -> [ClassProducts<E>; K] {
    let half = half();
    let lambda1_constant = E::from_i64(i64::from(3 * GAMMA2 + 1)) * half;
    let lambda2_constant = E::from_i64(i64::from(GAMMA2 + 1)) * half;
    let delta2_constant = E::from_i64(-i64::from(GAMMA2 + 1));
    core::array::from_fn(|kappa| ClassProducts {
        lambda1: lambda1_constant * eq_at - etilde[kappa] * half,
        lambda2: lambda2_constant * eq_at - etilde[kappa] * half,
        delta1: etilde_top[kappa] * half,
        delta2: delta2_constant * eq_at + etilde[kappa] + etilde_top[kappa] * half,
    })
}

/// The right-hand sides of (4.1), (4.3) and (4.4) from the public data;
/// (4.2) sums to zero. `sum_x eq(tau_ring, x) = 1` over the padded domain
/// moves the constant parts `L_0 = -gamma2 + e` and `D_0 = 2 gamma2 - e` of
/// the interpolants (2.3) to these constants.
#[must_use]
pub fn relation_claims(
    derived: &[DerivedRecord],
    psi: &[E; K],
    tau_ring: &[E],
    class_sums: &[E; K],
) -> RelationClaims {
    let gamma2 = E::from_i64(i64::from(GAMMA2));
    let two_gamma2 = gamma2 + gamma2;
    let ring = target_claim(derived, psi, tau_ring)
        + psi
            .iter()
            .zip(class_sums)
            .fold(E::zero(), |sum, (&psi, &e)| sum + psi * (e - gamma2));
    RelationClaims {
        ring,
        ab: core::array::from_fn(|kappa| two_gamma2 - class_sums[kappa]),
        hint: E::from_i64(i64::from(OMEGA_I32 - Family::Sigma.offset())),
    }
}
