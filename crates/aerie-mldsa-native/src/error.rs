//! Why a record is refused before anything is committed.

use core::fmt::{Display, Formatter};

use super::digits::Family;

/// Errors of the native ML-DSA layer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// A byte string does not fit its fixed-size wrapper.
    Length {
        kind: &'static str,
        actual: usize,
        expected: usize,
    },
    /// A revealed `w1` block holds a field outside `[0, m)`, which is not a
    /// `w1Encode` output.
    W1Range,
    /// The hint block violates FIPS 204 Algorithm 21 (`HintBitUnpack`).
    Hint(&'static str),
    /// `|z|_inf >= gamma1 - beta`, which FIPS 204 Algorithm 3 rejects.
    ZBound,
    /// `SHAKE256(mu || w1Encode(w1))` is not the signature's `c_tilde`.
    Challenge,
    /// A witness value leaves the digit window of its family (Section 3).
    Window { family: Family, value: i64 },
    /// `u` lies in none of the three accepted intervals (2.2) of its `w1`,
    /// or a committed `s` is not one of the classes `{-1, 0, 1}`.
    HintClass,
    /// The class derived from `u` contradicts the signature's own hint bit,
    /// `s^2 != h`: the signature is not the one FIPS 204 accepted.
    HintBit,
    /// More than `omega` hint bits, or `weight + sigma != omega`.
    HintWeight,
    /// `a + b != D(s)`: the two one-sided windows of `u` do not meet at the
    /// interval length, so `u` is not pinned to `U(s)`.
    IntervalLink,
    /// `A z - (a + L(s)) - T` is not `q v` in some coefficient.
    Relation,
}

impl Display for Error {
    fn fmt(&self, formatter: &mut Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Length {
                kind,
                actual,
                expected,
            } => write!(formatter, "{kind} has {actual} bytes; expected {expected}"),
            Self::W1Range => write!(formatter, "w1 encoding holds a value outside [0, m)"),
            Self::Hint(reason) => write!(formatter, "malformed hint: {reason}"),
            Self::ZBound => write!(formatter, "z exceeds gamma1 - beta"),
            Self::Challenge => write!(formatter, "recomputed c_tilde differs from the signature"),
            Self::Window { family, value } => write!(
                formatter,
                "{value} leaves the {family} window [{}, {}]",
                family.lower(),
                family.upper()
            ),
            Self::HintClass => write!(formatter, "u is in no accepted interval of its w1"),
            Self::HintBit => write!(
                formatter,
                "derived hint class contradicts the signature's hint"
            ),
            Self::HintWeight => write!(formatter, "hint weight and slack do not sum to omega"),
            Self::IntervalLink => write!(formatter, "a + b differs from the interval length D(s)"),
            Self::Relation => write!(formatter, "A z - u - T is not q v"),
        }
    }
}

impl std::error::Error for Error {}

/// Result type of this crate.
pub type Result<T> = core::result::Result<T, Error>;
