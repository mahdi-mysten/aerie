//! The hint class table of `specs/mldsa.md` (2.2)-(2.3): for a public `w1`
//! value, which centered `u = w' - 2 gamma2 w1` FIPS 204 `Decompose` and
//! `UseHint` accept, split by hint class `s in {-1, 0, +1}`, and the
//! degree-two interpolants through which the PIOP folds the three intervals
//! into one window link per coefficient.
//!
//! Everything is integer arithmetic. The interpolants of (2.3) have
//! half-integer coefficients, so they are stored doubled; the odd parts pair
//! up as `s (s + 1)`, which is even for every integer `s`, so halving is
//! exact and no float or rational appears.

use super::{
    codec::W1Bytes,
    params::{GAMMA2, K, N, TWO_GAMMA2, W1_VALUES},
};

/// The public class indicators of one coefficient: `e = [w1 != 0]` and
/// `e_top = [w1 = m - 1]` for the `m = (q - 1)/(2 gamma2)` values of `w1`,
/// each `0` or `1`.
///
/// They carry the two places where `Decompose` departs from plain rounding.
/// `q - 1 = m * 2 gamma2`, so the top residue class `r in (q - 1 - gamma2,
/// q - 1]` decomposes to `r1 = 0` with `r0` shifted down by one (Algorithm
/// 36): that widens `U(0)` and moves `U(-1)` at `w1 = 0`, and lengthens
/// `U(+1)` by one at `w1 = m - 1`, where the hint wraps `r1 = 0` to `m - 1`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Indicators {
    pub e: i32,
    pub e_top: i32,
}

/// The hint classes, in the order the digit alphabet lists them.
pub const CLASSES: [i8; 3] = [-1, 0, 1];

impl Indicators {
    /// Indicators of a `w1` value. Panics outside `[0, m)`, which no
    /// `UseHint` output holds and [`W1Bytes`] refuses at parse.
    #[must_use]
    pub fn of(w1: i32) -> Self {
        assert!((0..W1_VALUES).contains(&w1), "w1 = {w1} is outside [0, m)");
        Self {
            e: i32::from(w1 != 0),
            e_top: i32::from(w1 == W1_VALUES - 1),
        }
    }

    /// `2 L(s)` as `[c0, c1, c2]` with `L(s) = (c0 + c1 s + c2 s^2) / 2`:
    /// the lower endpoint interpolant of (2.3). `c1` and `c2` are the
    /// coefficients the public tables `Lambda1`, `Lambda2` of (4.0) carry
    /// (halved there in the field).
    #[must_use]
    pub const fn lower_doubled(self) -> [i32; 3] {
        [
            2 * (-GAMMA2 + self.e),
            3 * GAMMA2 + 1 - self.e,
            GAMMA2 + 1 - self.e,
        ]
    }

    /// `2 D(s)` as `[c0, c1, c2]` with `D(s) = H(s) - L(s)`: the interval
    /// length interpolant of (2.3), whose `c1`, `c2` are the `Delta1`,
    /// `Delta2` coefficients of (4.0).
    #[must_use]
    pub const fn length_doubled(self) -> [i32; 3] {
        [
            2 * (TWO_GAMMA2 - self.e),
            self.e_top,
            -TWO_GAMMA2 - 2 + 2 * self.e + self.e_top,
        ]
    }

    /// `L(s)`: the lower endpoint of `U(s)` for `s in {-1, 0, 1}`, extended
    /// to every integer `s` by the interpolant.
    #[must_use]
    pub fn lower(self, s: i32) -> i32 {
        halve(self.lower_doubled(), s)
    }

    /// `D(s) = H(s) - L(s)`: the interval length on the classes, and
    /// negative for every integer `s` outside `{-1, 0, 1}`, which is what
    /// lets two nonnegative windows tied by `a + b = D(s)` pin `s` to the
    /// classes without a separate Boolean check.
    #[must_use]
    pub fn length(self, s: i32) -> i32 {
        halve(self.length_doubled(), s)
    }

    /// `H(s) = L(s) + D(s)`: the upper endpoint of `U(s)`.
    #[must_use]
    pub fn upper(self, s: i32) -> i32 {
        self.lower(s) + self.length(s)
    }

    /// The hint class of a centered `u`: `Some(s)` when `u in U(s)`, that
    /// is when `UseHint(s^2, 2 gamma2 w1 + u mod q) = w1` with the sign
    /// convention `s = -1` for `r0 > 0` and `s = +1` for `r0 <= 0`; `None`
    /// when no hint bit makes `UseHint` return `w1`. The three intervals are
    /// disjoint, so at most one class matches.
    #[must_use]
    pub fn class(self, u: i32) -> Option<i8> {
        CLASSES
            .into_iter()
            .find(|&s| (self.lower(i32::from(s))..=self.upper(i32::from(s))).contains(&u))
    }
}

/// `(c0 + c1 s + c2 s^2) / 2`, exact because `c1 + c2` is even in both
/// interpolants of (2.3), so `c1 s + c2 s^2 = c2 s (s + 1) + (c1 - c2) s`
/// is even for every integer `s`.
fn halve(doubled: [i32; 3], s: i32) -> i32 {
    let s = i64::from(s);
    let twice = i64::from(doubled[0]) + s * (i64::from(doubled[1]) + s * i64::from(doubled[2]));
    debug_assert_eq!(twice % 2, 0, "(2.3) is integer valued");
    i32::try_from(twice / 2).expect("the interpolants stay within 2^26 for |s| <= 8")
}

/// The indicators of every coefficient of a revealed `w1`, at cell
/// `kappa * 256 + j`: the per-cell public tables `e`, `e_top` of Section 4
/// that both roles form from the proof's `w1` block.
#[must_use]
pub fn indicators(w1_bytes: &W1Bytes) -> [Indicators; K * N] {
    let w1 = w1_bytes.decode();
    core::array::from_fn(|cell| Indicators::of(w1[cell / N][cell % N]))
}

#[cfg(test)]
mod tests {
    use super::super::{
        codec::{decompose, use_hint},
        params::Q,
        ring::reduce,
    };
    use super::*;

    /// All four indicator pairs; `(0, 1)` has no `w1` but (2.3) still has
    /// to behave there for the argument of Section 4 to need no case split.
    const PAIRS: [(i32, i32); 4] = [(0, 0), (1, 0), (1, 1), (0, 1)];

    /// Section 9, class table: over every `w1` and every `u` within two of
    /// the extreme interval endpoints, the class by (2.2) is exactly what
    /// FIPS 204 `Decompose` and `UseHint` accept, with the hint bit `s^2`
    /// and the sign of `r0` fixing `s`; and no `u` lies in two intervals.
    #[test]
    fn classes_match_fips_use_hint_exhaustively() {
        for w1 in 0..W1_VALUES {
            let indicators = Indicators::of(w1);
            for u in -TWO_GAMMA2 - 2..=TWO_GAMMA2 + 2 {
                let r = reduce(i64::from(TWO_GAMMA2) * i64::from(w1) + i64::from(u));
                let (_, r0) = decompose(r);
                let expected = if use_hint(false, r) == w1 {
                    Some(0)
                } else if use_hint(true, r) == w1 {
                    Some(if r0 > 0 { -1 } else { 1 })
                } else {
                    None
                };
                assert_eq!(indicators.class(u), expected, "w1 = {w1}, u = {u}");
                let members = CLASSES
                    .iter()
                    .filter(|&&s| {
                        let s = i32::from(s);
                        (indicators.lower(s)..=indicators.upper(s)).contains(&u)
                    })
                    .count();
                assert!(members <= 1, "w1 = {w1}, u = {u} is in two intervals");
                assert_eq!(members == 1, expected.is_some());
            }
        }
    }

    /// (2.3) reproduces the endpoints of (2.2) on the three classes.
    #[test]
    fn interpolants_hit_the_interval_endpoints() {
        for (e, e_top) in PAIRS {
            let indicators = Indicators { e, e_top };
            assert_eq!(indicators.lower(0), -GAMMA2 + e);
            assert_eq!(indicators.upper(0), GAMMA2);
            assert_eq!(indicators.lower(-1), -TWO_GAMMA2 + e);
            assert_eq!(indicators.upper(-1), -GAMMA2 - 1 + e);
            assert_eq!(indicators.lower(1), GAMMA2 + 1);
            assert_eq!(indicators.upper(1), TWO_GAMMA2 + e_top);
            for s in CLASSES {
                let s = i32::from(s);
                assert_eq!(
                    indicators.length(s),
                    indicators.upper(s) - indicators.lower(s)
                );
            }
        }
    }

    /// `D(s) < 0` on the rest of the digit alphabet, with the margin the
    /// spec states at `|s| = 2`, and both doubled interpolants are even at
    /// every digit, so the halving never rounds.
    #[test]
    fn length_is_negative_outside_the_classes() {
        for (e, e_top) in PAIRS {
            let indicators = Indicators { e, e_top };
            for s in -8..=7 {
                for doubled in [indicators.lower_doubled(), indicators.length_doubled()] {
                    let twice = i64::from(doubled[0])
                        + i64::from(s)
                            * (i64::from(doubled[1]) + i64::from(s) * i64::from(doubled[2]));
                    assert_eq!(twice % 2, 0, "e = {e}, e_top = {e_top}, s = {s}");
                }
                if !CLASSES.contains(&(s as i8)) {
                    assert!(
                        indicators.length(s) < 0,
                        "e = {e}, e_top = {e_top}, s = {s}"
                    );
                }
            }
            assert!(indicators.length(2) <= -TWO_GAMMA2 + 6);
            assert!(indicators.length(-2) <= -TWO_GAMMA2 + 6);
        }
    }

    /// FIPS 204 Algorithm 36 transcribed line by line, `mod+-` by its
    /// definition in Section 2.3, as an oracle that shares nothing with
    /// `codec::decompose`.
    fn literal_decompose(r: i32) -> (i32, i32) {
        let alpha = 2 * GAMMA2;
        let r_plus = r.rem_euclid(Q);
        let mut r0 = r_plus.rem_euclid(alpha);
        if r0 > alpha / 2 {
            r0 -= alpha;
        }
        if r_plus - r0 == Q - 1 {
            (0, r0 - 1)
        } else {
            ((r_plus - r0) / alpha, r0)
        }
    }

    /// FIPS 204 Algorithm 40 on the literal decomposition.
    fn literal_use_hint(hint: bool, r: i32) -> i32 {
        let (r1, r0) = literal_decompose(r);
        if !hint {
            r1
        } else if r0 > 0 {
            (r1 + 1).rem_euclid(W1_VALUES)
        } else {
            (r1 - 1).rem_euclid(W1_VALUES)
        }
    }

    /// (2.2) against the literal transcription: for every `w1`, every `u`
    /// around the interval endpoints and a coarse walk over the rest of the
    /// centered range, the class is `s` exactly when the hint bit `s^2`
    /// makes Algorithm 40 return `w1`, the sign of `r0` fixing `s`.
    #[test]
    fn classes_match_a_literal_transcription_of_the_fips_algorithms() {
        let q = Q;
        let dense = -TWO_GAMMA2 - 2..=TWO_GAMMA2 + 2;
        let sparse = (-(q - 1) / 2..=(q - 1) / 2).step_by(4_099);
        for w1 in 0..W1_VALUES {
            let indicators = Indicators::of(w1);
            for u in dense.clone().chain(sparse.clone()) {
                let r = reduce(i64::from(TWO_GAMMA2) * i64::from(w1) + i64::from(u));
                let expected = if literal_use_hint(false, r) == w1 {
                    Some(0)
                } else if literal_use_hint(true, r) == w1 {
                    Some(if literal_decompose(r).1 > 0 { -1 } else { 1 })
                } else {
                    None
                };
                assert_eq!(indicators.class(u), expected, "w1 = {w1}, u = {u}");
            }
        }
    }

    /// The top residue class is the only place the intervals move. At
    /// `w1 = 0` the residues `r in (q - 1 - gamma2, q - 1]`, that is
    /// `u in [-gamma2, -1]`, decompose to `r1 = 0`, so they need no hint and
    /// `U(-1)` sits one lower than at `w1 >= 1`. At `w1 = m - 1` the residue
    /// `r = 0` alone gives `u = 2 gamma2 + 1`, with the hint wrapping
    /// `r1 = 0` to `m - 1`.
    #[test]
    fn top_residue_class_explains_the_corrections() {
        let q = Q;
        let zero = Indicators::of(0);
        for u in -GAMMA2..=-1 {
            let r = reduce(i64::from(u));
            assert!(r > q - 1 - GAMMA2 && r < q);
            assert_eq!(literal_decompose(r).0, 0);
            assert_eq!(zero.class(u), Some(0));
        }
        assert_eq!(zero.class(-GAMMA2 - 1), Some(-1));
        assert_eq!(zero.class(-TWO_GAMMA2), Some(-1));
        assert_eq!(zero.class(-TWO_GAMMA2 - 1), None);
        let one = Indicators::of(1);
        assert_eq!(one.class(-GAMMA2 + 1), Some(0));
        assert_eq!(one.class(-GAMMA2), Some(-1));
        assert_eq!(one.class(-TWO_GAMMA2 + 1), Some(-1));
        assert_eq!(one.class(-TWO_GAMMA2), None);
        let top = W1_VALUES - 1;
        let at_top = Indicators::of(top);
        assert_eq!(
            reduce(i64::from(TWO_GAMMA2) * i64::from(top) + i64::from(TWO_GAMMA2) + 1),
            0
        );
        assert_eq!(literal_use_hint(true, 0), top);
        assert_eq!(at_top.class(TWO_GAMMA2 + 1), Some(1));
        assert_eq!(at_top.class(TWO_GAMMA2 + 2), None);
        assert_eq!(Indicators::of(top - 1).class(TWO_GAMMA2 + 1), None);
    }

    #[test]
    fn indicators_follow_the_w1_values() {
        // Coefficient 1 of `w1_0` is `m - 1`, coefficient 0 of `w1_1` is 3.
        let mut w1 = [[0; N]; K];
        w1[0][1] = W1_VALUES - 1;
        w1[1][0] = 3;
        let table = indicators(&W1Bytes::encode(&w1));
        assert_eq!(table[0], Indicators { e: 0, e_top: 0 });
        assert_eq!(table[1], Indicators { e: 1, e_top: 1 });
        assert_eq!(table[N], Indicators { e: 1, e_top: 0 });
        assert_eq!(table.iter().filter(|i| i.e == 1).count(), 2);
    }
}
