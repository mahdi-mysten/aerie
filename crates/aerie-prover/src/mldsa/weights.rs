//! The prover's side of the public weights `W_m` of Section 5 and of the
//! public class tables (4.0): the materialized tables the sumcheck folds.
//!
//! `W_m` comes from the factorized negacyclic transform of `falcon.md`
//! (8.5)-(8.7), generalised from degree 512 and 1024 `i16` keys to degree
//! 256 `i32` entries in the extension field: the transform is linear in the
//! key, so each `(record, m)` runs one transform over
//! `sum_kappa psi_kappa A^dagger_{kappa,m}` instead of one per row. Each
//! class product is folded as one table. The verifier evaluates the same
//! multilinear extensions without materializing them
//! (`aerie_mldsa`'s `weights`), and the tests compare the two.

use super::native::{
    hint::Indicators,
    params::{K, L, N},
    ring::Poly,
};
use jolt_field::{One as _, Ring as _, Zero as _};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

pub(super) use super::shared::internals::weights::*;
use super::statement::DerivedRecord;
use super::{Shape, COEFFICIENT_VARS};
use crate::protocol::algebra::eq_table;
use crate::substrate::OpeningField as E;

/// `h^dagger` of (8.6), lifted: `h^dagger[0] = h[0]`, `h^dagger[j] = -h[n-j]`.
fn adjoint(poly: &Poly) -> [E; N] {
    let mut out = [E::zero(); N];
    out[0] = E::from_i64(i64::from(poly[0]));
    for (j, cell) in out.iter_mut().enumerate().skip(1) {
        *cell = -E::from_i64(i64::from(poly[N - j]));
    }
    out
}

/// `A (*) w^(0)` for `w^(0)[k] = eq(point, k)`, by the recurrence (8.7):
/// split `A(X) = A_0(Y) + X A_1(Y)`, rotate `A_1` by `Y` under `Y^{D/2} = -1`,
/// and recurse on the even and odd halves with the remaining coordinates.
pub(super) fn negacyclic_eq_transform(input: &[E], point: &[E]) -> Vec<E> {
    debug_assert_eq!(input.len(), 1 << point.len());
    let Some((&z, rest)) = point.split_first() else {
        return input.to_vec();
    };
    let half = input.len() / 2;
    let f1 = z;
    let f0 = E::one() - z;
    let mut even = Vec::with_capacity(half);
    let mut odd = Vec::with_capacity(half);
    for k in 0..half {
        let a0 = input[2 * k];
        let a1 = input[2 * k + 1];
        // rot(A_1)[k] = A_1[k - 1], and the wrap picks up the sign of X^D = -1.
        let rotated = if k == 0 {
            -input[input.len() - 1]
        } else {
            input[2 * k - 1]
        };
        even.push(f0 * a0 + f1 * rotated);
        odd.push(f1 * a0 + f0 * a1);
    }
    let even = negacyclic_eq_transform(&even, rest);
    let odd = negacyclic_eq_transform(&odd, rest);
    let mut out = Vec::with_capacity(input.len());
    for (even, odd) in even.into_iter().zip(odd) {
        out.push(even);
        out.push(odd);
    }
    out
}

/// The row of `W_m` for one live record, before its `eq(tau_sig, i)` factor:
/// `sum_kappa psi_kappa K_{A_{kappa,m}, tau_coef}`.
fn record_weights(record: &DerivedRecord, psi: &[E; K], tau_coef: &[E]) -> [Vec<E>; L] {
    core::array::from_fn(|m| {
        let mut combined = [E::zero(); N];
        for (kappa, row) in record.public.a.iter().enumerate() {
            let adjoint = adjoint(&row[m]);
            for (sum, value) in combined.iter_mut().zip(adjoint) {
                *sum += psi[kappa] * value;
            }
        }
        negacyclic_eq_transform(&combined, tau_coef)
    })
}

/// Materialize the five public weight tables `W_m` of (5.1) over the shared
/// domain. Padded records have zero rows.
pub(super) fn public_weights(
    shape: Shape,
    derived: &[DerivedRecord],
    psi: &[E; K],
    tau_ring: &[E],
) -> [Vec<E>; L] {
    debug_assert_eq!(derived.len(), shape.records);
    debug_assert_eq!(tau_ring.len(), shape.rounds());
    let (tau_coef, tau_sig) = tau_ring.split_at(COEFFICIENT_VARS);
    let row_scale = eq_table(tau_sig);
    let row = |(index, record): (usize, &DerivedRecord)| {
        let mut rows = record_weights(record, psi, tau_coef);
        for row in &mut rows {
            for value in row {
                *value *= row_scale[index];
            }
        }
        rows
    };
    #[cfg(feature = "parallel")]
    let rows: Vec<[Vec<E>; L]> = derived.par_iter().enumerate().map(row).collect();
    #[cfg(not(feature = "parallel"))]
    let rows: Vec<[Vec<E>; L]> = derived.iter().enumerate().map(row).collect();
    let mut tables: [Vec<E>; L] = core::array::from_fn(|_| vec![E::zero(); shape.cells()]);
    for (index, rows) in rows.into_iter().enumerate() {
        for (table, row) in tables.iter_mut().zip(rows) {
            table[index * N..(index + 1) * N].copy_from_slice(&row);
        }
    }
    tables
}

/// The scalars of (4.0) for one `(e, e_top)`: the linear and quadratic
/// coefficients of `2 L(s)` and `2 D(s)`, halved.
fn class_scalars(indicators: Indicators) -> ClassProducts<E> {
    let half = half();
    let lower = indicators.lower_doubled();
    let length = indicators.length_doubled();
    ClassProducts {
        lambda1: E::from_i64(i64::from(lower[1])) * half,
        lambda2: E::from_i64(i64::from(lower[2])) * half,
        delta1: E::from_i64(i64::from(length[1])) * half,
        delta2: E::from_i64(i64::from(length[2])) * half,
    }
}

/// The indicators of a cell as an index into the four `(e, e_top)` cases.
fn class_code(indicators: Indicators) -> usize {
    (indicators.e + 2 * indicators.e_top) as usize
}

/// Materialize the `4 k` product tables (4.0) over the shared domain from
/// `eq(tau_ring, x)` and the indicators of the live records. Padded records
/// have `e = e_top = 0`, the indicators of `w1 = 0`.
pub(super) fn class_tables(
    shape: Shape,
    derived: &[DerivedRecord],
    eq_ring: &[E],
) -> [ClassProducts<Vec<E>>; K] {
    debug_assert_eq!(eq_ring.len(), shape.cells());
    let scalars: [ClassProducts<E>; 4] = core::array::from_fn(|code| {
        class_scalars(Indicators {
            e: (code & 1) as i32,
            e_top: (code >> 1) as i32,
        })
    });
    let padded = class_code(Indicators { e: 0, e_top: 0 });
    let kappa_tables = |kappa: usize| {
        let mut tables = ClassProducts {
            lambda1: Vec::with_capacity(shape.cells()),
            lambda2: Vec::with_capacity(shape.cells()),
            delta1: Vec::with_capacity(shape.cells()),
            delta2: Vec::with_capacity(shape.cells()),
        };
        for (cell, &eq) in eq_ring.iter().enumerate() {
            let record = cell / N;
            let code = derived.get(record).map_or(padded, |record| {
                class_code(record.indicators[kappa * N + cell % N])
            });
            let scalar = &scalars[code];
            tables.lambda1.push(eq * scalar.lambda1);
            tables.lambda2.push(eq * scalar.lambda2);
            tables.delta1.push(eq * scalar.delta1);
            tables.delta2.push(eq * scalar.delta2);
        }
        tables
    };
    #[cfg(feature = "parallel")]
    let tables: Vec<_> = (0..K).into_par_iter().map(kappa_tables).collect();
    #[cfg(not(feature = "parallel"))]
    let tables: Vec<_> = (0..K).map(kappa_tables).collect();
    tables
        .try_into()
        .unwrap_or_else(|_| unreachable!("one table set per kappa"))
}
