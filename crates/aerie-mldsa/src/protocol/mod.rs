//! ML-DSA aggregation, `specs/mldsa.md` wire v1: the verifier and the
//! protocol both roles share, compiled once per parameter set by
//! `crate::mldsa44` and `crate::mldsa65`; `native` is the matching
//! instantiation of `aerie-mldsa-native`. The prover is `aerie-prover`'s
//! `mldsa44` and `mldsa65`.
//!
//! Every record reveals its `w1`; the verifier recomputes the challenge
//! natively and the proof shows the exact statement (2.1) of FIPS 204
//! Algorithm 3 for all records at once: `|z|_inf <= Z_B`, hint weight at
//! most `omega`, and `UseHint(h, A z - c t1 2^d) = w1`, with the hint class
//! of every coefficient pinned to the intervals (2.2). Everything committed
//! is one of the width-4 digit tables of Section 3 on one Boolean domain
//! (166 for ML-DSA-65, 114 for ML-DSA-44), so the three Falcon digit
//! kernels, one Akita group and one opening carry the whole batch; stage
//! three adds the `l + k + 2` relation instances (4.1)-(4.4) that tie the
//! digits to the statement.
//!
//! The transcript is [`transcript::Transcript`]: Falcon's Blake2b backend
//! under the ML-DSA protocol tag, with an ordered event plan and scheduled
//! work on every field site (`specs/mldsa-ledger.md`). The format is not
//! frozen and has had no external review.

pub(crate) use super::native;
use aerie_falcon::error::{AggregationError as Error, UnsupportedBatch};
use aerie_falcon::protocol::zero_extension::pcs_length;
use akita_params::PolynomialGroupLayout;
use native::params::N;

pub mod setup;
pub mod stage1;
pub mod stage2;
pub mod stage3;
pub mod statement;
pub mod transcript;
pub mod verify;
pub mod weights;
pub mod wire;

pub use native::digits::SOURCE_COUNT;

/// The Akita commitment family of the digit tables (Section 7); its catalog
/// holds the rows of both parameter sets, keyed by the table count.
pub type Config = aerie_pcs_config::configs::Fp64SignedWidth4Mldsa;

/// Coefficient variables: `log2 n` for `n = 256`.
pub const COEFFICIENT_VARS: usize = 8;
/// The catalog ends at `nv = 16`, so `N* <= 256` (Section 7).
pub const MAX_RECORDS: usize = 256;

/// Protocol identity. The domain opens the records digest, the magic and
/// [`WIRE_VERSION`] open the wire header, and [`PARAMETER_SET`] is in both
/// and in the instance record, so a proof is bound to the protocol version
/// and to one of ML-DSA-44 and ML-DSA-65 before the first challenge.
pub const PROTOCOL_DOMAIN: &[u8] = b"aerie/mldsa/v1";
/// The 16-byte frame magic: the domain, zero-padded.
pub const WIRE_MAGIC: &[u8; 16] = b"aerie/mldsa/v1\0\0";
/// Wire version, LE16 at offset 16. An incompatible transcript or encoding
/// change takes a new number.
pub const WIRE_VERSION: u16 = 1;
/// The parameter-set byte at offset 18: 44 or 65.
pub const PARAMETER_SET: u8 = native::params::PARAMETER_SET;

/// Live and padded record counts of one batch and the geometry they fix.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Shape {
    /// Live records `N`.
    pub records: usize,
    /// `N* = next_power_of_two(N)`.
    pub padded: usize,
}

impl Shape {
    /// The shape of a batch of `records` live records.
    pub fn new(records: usize) -> Result<Self, Error> {
        if records == 0 || records > MAX_RECORDS {
            return Err(UnsupportedBatch::RecordCount { records }.into());
        }
        Ok(Self {
            records,
            padded: records.next_power_of_two(),
        })
    }

    /// Reject a padded count that is not the canonical one for `records`.
    pub(crate) fn with_padded(records: usize, padded: usize) -> Result<Self, Error> {
        let shape = Self::new(records)?;
        if shape.padded != padded {
            return Err(UnsupportedBatch::Shape {
                degree: N,
                records: padded,
            }
            .into());
        }
        Ok(shape)
    }

    /// Logical cells of every table: `256 N*`.
    #[must_use]
    pub const fn cells(self) -> usize {
        N * self.padded
    }

    /// `d_sig = log2 N*`, also the length of `tau_hint`.
    #[must_use]
    pub const fn record_vars(self) -> usize {
        self.padded.trailing_zeros() as usize
    }

    /// Sumcheck rounds of every stage: `8 + d_sig`.
    #[must_use]
    pub const fn rounds(self) -> usize {
        COEFFICIENT_VARS + self.record_vars()
    }

    /// Variables of the zero-extended physical table.
    #[must_use]
    pub fn physical_vars(self) -> usize {
        pcs_length(self.cells()).trailing_zeros() as usize
    }

    /// The one committed group: every digit table on the physical domain.
    #[must_use]
    pub fn layout(self) -> PolynomialGroupLayout {
        PolynomialGroupLayout::new(self.physical_vars(), SOURCE_COUNT)
    }
}
