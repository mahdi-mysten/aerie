//! Balanced base-16 digits of `specs/mldsa.md` (3.1) and the committed
//! tables of Section 3: 166 for ML-DSA-65, 114 for ML-DSA-44.
//!
//! A family with `t` digits and window `[lo, lo + 16^t - 1]` encodes `x`
//! as `sum_s 16^s a_s + C` with digits `a_s in [-8, 7]` and
//! `C = 8 (16^t - 1)/15 + lo`, so all digits `-8` give `lo` and all `7`
//! give `hi`. Every table is a width-4 signed polynomial, and the offset is
//! a per-family constant that applies to every row alike: padded records
//! hold the padded witness of [`Witness::padded`], which satisfies the same
//! identities as a live record, so no live-row selector exists.

use core::fmt::{Display, Formatter};

use super::{
    params::{K, L, N, OMEGA_I32, Q, U_INFINITY_BOUND, V_DIGITS, Z_B},
    relation::Witness,
};

/// Smallest digit.
pub const DIGIT_MIN: i8 = -8;
/// Largest digit.
pub const DIGIT_MAX: i8 = 7;
/// Digits of the widest family any parameter set has, `V` of ML-DSA-65.
pub const MAX_DIGITS: usize = 8;
/// Digit tables of one record: `5 l` each for `Z` and `Zbar`, `5 k` each
/// for `A` and `B`, `k` for `S`, `V_DIGITS k` for `V` and 2 for `Sigma`.
pub const SOURCE_COUNT: usize = Family::Sigma.first_source() + Family::Sigma.tables();

/// The committed source families, in canonical order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Family {
    /// `z_m`, `l` ring elements; the window starts at `-Z_B`.
    Z,
    /// `-z_m`; with `z + zbar = 0` its window gives `z <= Z_B`.
    Zbar,
    /// `a_kappa = u_kappa - L(s_kappa) >= 0`.
    A,
    /// `b_kappa = H(s_kappa) - u_kappa >= 0`.
    B,
    /// The hint class `s_kappa`, one digit; honest values are `{-1, 0, 1}`.
    S,
    /// The integer quotient `v_kappa = (A z - u - T)_kappa / q`.
    V,
    /// `sigma = omega - weight(h)` at coefficient cell 0 of each record,
    /// digits `0` elsewhere.
    Sigma,
}

impl Family {
    /// Canonical order of the families.
    pub const ALL: [Self; 7] = [
        Self::Z,
        Self::Zbar,
        Self::A,
        Self::B,
        Self::S,
        Self::V,
        Self::Sigma,
    ];

    /// The spec's name of the family.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Z => "Z",
            Self::Zbar => "Zbar",
            Self::A => "A",
            Self::B => "B",
            Self::S => "S",
            Self::V => "V",
            Self::Sigma => "Sigma",
        }
    }

    /// Ring elements in the family.
    #[must_use]
    pub const fn polys(self) -> usize {
        match self {
            Self::Z | Self::Zbar => L,
            Self::A | Self::B | Self::S | Self::V => K,
            Self::Sigma => 1,
        }
    }

    /// Digits per coefficient, `t`.
    #[must_use]
    pub const fn digits(self) -> usize {
        match self {
            Self::Z | Self::Zbar | Self::A | Self::B => 5,
            Self::S => 1,
            Self::V => V_DIGITS,
            Self::Sigma => 2,
        }
    }

    /// Lower end `lo` of the window: the value all digits `-8` encode.
    #[must_use]
    pub const fn lower(self) -> i32 {
        match self {
            Self::Z | Self::Zbar => -Z_B,
            Self::A | Self::B | Self::Sigma => 0,
            Self::S => DIGIT_MIN as i32,
            // Centered: `[-2^(4t - 1), 2^(4t - 1) - 1]`, the whole of `i32`
            // at `t = 8`.
            Self::V => (-(1_i64 << (4 * V_DIGITS - 1))) as i32,
        }
    }

    /// Upper end `hi = lo + 16^t - 1` of the window: all digits `7`.
    #[must_use]
    pub const fn upper(self) -> i32 {
        (self.lower() as i64 + self.span() - 1) as i32
    }

    /// Values in the window, `16^t`.
    #[must_use]
    pub const fn span(self) -> i64 {
        1 << (4 * self.digits())
    }

    /// The affine offset `C = 8 (16^t - 1)/15 + lo` of (3.1), which the
    /// verifier adds to the recombined digits.
    #[must_use]
    pub const fn offset(self) -> i32 {
        (8 * (self.span() - 1) / 15 + self.lower() as i64) as i32
    }

    /// Whether `x` lies in the window.
    #[must_use]
    pub const fn contains(self, x: i64) -> bool {
        self.lower() as i64 <= x && x <= self.upper() as i64
    }

    /// Tables of the family: ring elements times digits.
    #[must_use]
    pub const fn tables(self) -> usize {
        self.polys() * self.digits()
    }

    /// Index of the family's first table in the canonical order.
    #[must_use]
    pub const fn first_source(self) -> usize {
        match self {
            Self::Z => 0,
            Self::Zbar => Self::Z.first_source() + Self::Z.tables(),
            Self::A => Self::Zbar.first_source() + Self::Zbar.tables(),
            Self::B => Self::A.first_source() + Self::A.tables(),
            Self::S => Self::B.first_source() + Self::B.tables(),
            Self::V => Self::S.first_source() + Self::S.tables(),
            Self::Sigma => Self::V.first_source() + Self::V.tables(),
        }
    }

    /// The balanced digits of `x` per (3.1), least significant first.
    /// Panics outside the window; witnesses are checked before they are
    /// laid out, so a panic here is a caller bug, not an input.
    #[must_use]
    pub fn encode(self, x: i32) -> Digits {
        assert!(
            self.contains(i64::from(x)),
            "{x} is outside the {self} window [{}, {}]",
            self.lower(),
            self.upper()
        );
        // `x - lo` is the plain base-16 expansion shifted by 8 per digit.
        let shifted = (i64::from(x) - i64::from(self.lower())) as u32;
        let mut digits = [0; MAX_DIGITS];
        for (s, digit) in digits.iter_mut().enumerate().take(self.digits()) {
            *digit = ((shifted >> (4 * s)) & 15) as i8 - 8;
        }
        Digits {
            len: self.digits(),
            digits,
        }
    }

    /// The affine recombination (3.1) of one cell's digits, least
    /// significant first. Panics unless exactly `t` digits are given.
    #[must_use]
    pub const fn decode(self, digits: &[i8]) -> i32 {
        assert!(digits.len() == self.digits(), "digit count of the family");
        // The recombined digits of an eight-digit family leave `i32`
        // before the offset brings them back into the window.
        let mut acc = 0_i64;
        let mut s = digits.len();
        while s > 0 {
            s -= 1;
            acc = acc * 16 + digits[s] as i64;
        }
        let value = acc + self.offset() as i64;
        assert!(self.contains(value), "digits outside the alphabet");
        value as i32
    }
}

impl Display for Family {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> core::fmt::Result {
        formatter.write_str(self.name())
    }
}

const _: () = assert!(Family::V.digits() <= MAX_DIGITS);
const _: () = assert!(Family::S.offset() == 0);
const _: () = assert!(Family::Sigma.offset() == 136);
const _: () = assert!(Family::Z.upper() == (1 << 20) - 1 - Z_B);
const _: () = assert!(Family::A.upper() == (1 << 20) - 1);
const _: () = assert!(Family::S.upper() == DIGIT_MAX as i32);
const _: () = assert!(Family::V.upper() as i64 == -(Family::V.lower() as i64) - 1);
const _: () = assert!(Family::Sigma.upper() == 255);
// Completeness: the windows hold every value an accepted signature
// produces, so no signature FIPS 204 accepts is left without a witness.
// `|z| <= Z_B`, `0 <= a, b <= 2 gamma2 + 1`, `0 <= sigma <= omega`.
const _: () = assert!(Family::Z.upper() >= Z_B && Family::Zbar.upper() >= Z_B);
const _: () = assert!(Family::A.upper() >= U_INFINITY_BOUND);
const _: () = assert!(Family::B.upper() >= U_INFINITY_BOUND);
const _: () = assert!(Family::Sigma.upper() >= OMEGA_I32);
const _: () = assert!(V_WORST_CASE <= Family::V.upper() as u64);

/// The largest `|v|` an accepted signature can produce, over every key and
/// every adversarial choice of `z`: `q v = (A z - u - T)` coefficientwise
/// with `l n` products of `|A| <= (q - 1)/2` by `|z| <= Z_B`,
/// `|u| <= 2 gamma2 + 1` and `|T| <= (q - 1)/2`. A signer who picks the
/// signs of `z` against one row of its own `A` gets within a factor of two
/// of this bound, so the `V` window has to cover all of it rather than the
/// `2^24` that honest signatures reach.
pub const V_WORST_CASE: u64 = ((L * N) as u64 * ((Q as u64 - 1) / 2) * Z_B as u64
    + U_INFINITY_BOUND as u64
    + (Q as u64 - 1) / 2)
    / Q as u64;

/// The digits of one value, least significant first, as many as the
/// family has.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Digits {
    len: usize,
    digits: [i8; MAX_DIGITS],
}

impl core::ops::Deref for Digits {
    type Target = [i8];

    fn deref(&self) -> &[i8] {
        &self.digits[..self.len]
    }
}

/// One of the digit tables: digit `digit` of ring element `poly`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Source {
    pub family: Family,
    pub poly: usize,
    pub digit: usize,
}

impl Source {
    /// Position in the canonical order `Z_0` digits `0..4`, ..., `Sigma`
    /// digits `0, 1`.
    #[must_use]
    pub const fn index(self) -> usize {
        self.family.first_source() + self.poly * self.family.digits() + self.digit
    }
}

/// The table at canonical position `index < SOURCE_COUNT`.
#[must_use]
pub fn source(index: usize) -> Source {
    assert!(index < SOURCE_COUNT, "source index {index} out of range");
    let family = Family::ALL
        .into_iter()
        .rev()
        .find(|family| family.first_source() <= index)
        .expect("Z starts at 0");
    let within = index - family.first_source();
    Source {
        family,
        poly: within / family.digits(),
        digit: within % family.digits(),
    }
}

/// All tables in canonical order.
pub fn sources() -> impl Iterator<Item = Source> {
    (0..SOURCE_COUNT).map(source)
}

/// `N* = max(next_power_of_two(N), 1)`.
#[must_use]
pub const fn padded_records(live: usize) -> usize {
    if live == 0 {
        1
    } else {
        live.next_power_of_two()
    }
}

/// Lay a batch into the digit tables over the shared domain: cell
/// `i * 256 + j` holds coefficient `j` of record `i`, and records past the
/// batch hold [`Witness::padded`]. The `Sigma` tables carry the two digits
/// of `sigma` at cell `j = 0` of each record and digits `0` elsewhere, which
/// the hint count (4.4) reads as zero and the affine decoding as the
/// offset `136`.
///
/// Panics if a value leaves its family's window; witnesses come from
/// [`exact_witness`](super::exact_witness) or pass
/// [`check_witness`](super::check_witness) first.
#[must_use]
pub fn digit_tables(witnesses: &[Witness]) -> Vec<Vec<i8>> {
    let records = padded_records(witnesses.len());
    let padded = Witness::padded();
    let mut tables = Vec::with_capacity(SOURCE_COUNT);
    for family in Family::ALL {
        for poly in 0..family.polys() {
            let mut columns = vec![vec![0_i8; N * records]; family.digits()];
            for record in 0..records {
                let witness = witnesses.get(record).unwrap_or(&padded);
                for (j, &x) in witness.values(family, poly).iter().enumerate() {
                    let digits = family.encode(x);
                    for (column, &digit) in columns.iter_mut().zip(digits.iter()) {
                        column[record * N + j] = digit;
                    }
                }
            }
            tables.extend(columns);
        }
    }
    debug_assert_eq!(tables.len(), SOURCE_COUNT);
    tables
}

/// The value a cell of one ring element holds across its digit tables,
/// the verifier's affine recombination of (3.1).
#[must_use]
pub fn table_value(tables: &[Vec<i8>], family: Family, poly: usize, cell: usize) -> i32 {
    let first = Source {
        family,
        poly,
        digit: 0,
    }
    .index();
    let digits: Vec<i8> = tables[first..first + family.digits()]
        .iter()
        .map(|table| table[cell])
        .collect();
    family.decode(&digits)
}

#[cfg(test)]
mod tests {
    use super::super::{check_witness, codec::W1Bytes, params::GAMMA2, relation::zero_public_key};
    use super::*;

    #[test]
    fn every_family_round_trips_on_its_window_edges() {
        for family in Family::ALL {
            let (lo, hi) = (family.lower(), family.upper());
            assert_eq!(i64::from(hi) - i64::from(lo) + 1, family.span());
            for x in [lo, lo + 1, -1, 0, 1, family.offset(), hi - 1, hi] {
                if !family.contains(i64::from(x)) {
                    continue;
                }
                let digits = family.encode(x);
                assert_eq!(digits.len(), family.digits());
                assert!(digits.iter().all(|d| (DIGIT_MIN..=DIGIT_MAX).contains(d)));
                assert_eq!(family.decode(&digits), x, "{family} at {x}");
            }
            assert!(family.encode(lo).iter().all(|&d| d == DIGIT_MIN));
            assert!(family.encode(hi).iter().all(|&d| d == DIGIT_MAX));
            assert!(family.encode(family.offset()).iter().all(|&d| d == 0));
            assert!(!family.contains(i64::from(lo) - 1));
            assert!(!family.contains(i64::from(hi) + 1));
        }
        assert_eq!(&Family::S.encode(-1)[..], &[-1]);
        assert_eq!(&Family::S.encode(1)[..], &[1]);
        assert_eq!(&Family::Sigma.encode(136)[..], &[0, 0]);
        let omega = Family::Sigma.encode(OMEGA_I32);
        assert_eq!(
            i32::from(omega[0]) + 16 * i32::from(omega[1]),
            OMEGA_I32 - 136
        );
        assert_eq!(&Family::Z.encode(Z_B)[..], &Family::Zbar.encode(Z_B)[..]);
    }

    #[test]
    #[should_panic(expected = "outside the Z window")]
    fn encode_rejects_values_past_the_window() {
        let _ = Family::Z.encode(Family::Z.upper() + 1);
    }

    #[test]
    fn source_order_is_a_bijection() {
        let all: Vec<Source> = sources().collect();
        assert_eq!(all.len(), SOURCE_COUNT);
        for (index, src) in all.iter().enumerate() {
            assert_eq!(src.index(), index);
            assert!(src.poly < src.family.polys());
            assert!(src.digit < src.family.digits());
        }
        let at = |index: usize| (all[index].family, all[index].poly, all[index].digit);
        // Families are contiguous, in canonical order, digits innermost.
        let mut next = 0;
        for family in Family::ALL {
            assert_eq!(family.first_source(), next);
            assert_eq!(at(next), (family, 0, 0));
            next += family.tables();
            assert_eq!(
                at(next - 1),
                (family, family.polys() - 1, family.digits() - 1)
            );
        }
        assert_eq!(next, SOURCE_COUNT);
        assert_eq!(
            Family::ALL.iter().map(|f| f.tables()).sum::<usize>(),
            SOURCE_COUNT
        );
    }

    #[test]
    fn padding_rounds_up_to_a_power_of_two() {
        assert_eq!(padded_records(0), 1);
        assert_eq!(padded_records(1), 1);
        assert_eq!(padded_records(3), 4);
        assert_eq!(padded_records(64), 64);
        assert_eq!(padded_records(65), 128);
    }

    /// The padded witness, encoded: `z = zbar = 0`, `a = b = gamma2`,
    /// `s = 0`, `v = 0`, `sigma = omega` at cell 0 and digits `0` elsewhere.
    #[test]
    fn empty_batch_is_one_padded_record() {
        let tables = digit_tables(&[]);
        assert_eq!(tables.len(), SOURCE_COUNT);
        assert!(tables.iter().all(|table| table.len() == N));
        let padded = Witness::padded();
        for family in Family::ALL {
            for poly in 0..family.polys() {
                for (cell, &value) in padded.values(family, poly).iter().enumerate() {
                    assert_eq!(table_value(&tables, family, poly, cell), value);
                }
            }
        }
        for poly in 0..K {
            assert_eq!(table_value(&tables, Family::A, poly, 7), GAMMA2);
            assert_eq!(table_value(&tables, Family::B, poly, 7), GAMMA2);
            assert_eq!(table_value(&tables, Family::V, poly, 7), 0);
            assert_eq!(table_value(&tables, Family::S, poly, 7), 0);
        }
        for poly in 0..L {
            assert_eq!(table_value(&tables, Family::Z, poly, 7), 0);
            assert_eq!(table_value(&tables, Family::Zbar, poly, 7), 0);
        }
        let sigma = Family::Sigma.first_source();
        assert_eq!(table_value(&tables, Family::Sigma, 0, 0), OMEGA_I32);
        assert!(tables[sigma][1..].iter().all(|&d| d == 0));
        assert!(tables[sigma + 1][1..].iter().all(|&d| d == 0));
    }

    /// Section 9, digits: the padded witness satisfies every identity of
    /// Section 4 against `A = 0`, `T = 0`, `w1 = 0`.
    #[test]
    fn padded_witness_passes_check_witness_on_zero_targets() {
        let padded = Witness::padded();
        assert_eq!(padded.hint_weight(), 0);
        check_witness(&zero_public_key(), &[[0; N]; K], &W1Bytes::zero(), &padded).unwrap();
    }
}
