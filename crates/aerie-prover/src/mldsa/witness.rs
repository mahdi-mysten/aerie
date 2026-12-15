//! Witness derivation from signatures and the prover's own check of them
//! (Section 3). Both read signatures, which the verifier never sees.

use super::native::{check_witness, exact_witness_from_decoded, SignatureBytes, Witness};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

use super::statement::{DerivedRecord, Record};
use crate::error::{AggregationError as Error, StatementMismatch};

/// A record the native layer refused, with its position in the batch.
#[derive(Debug)]
pub struct RecordError {
    pub record: usize,
    pub source: super::native::Error,
}

impl std::fmt::Display for RecordError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "record {}: {}", self.record, self.source)
    }
}

impl std::error::Error for RecordError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.source)
    }
}

fn record_error(record: usize, source: super::native::Error) -> Error {
    Error::backend(RecordError { record, source })
}

/// The native verification of Section 3: every signature is checked exactly
/// as FIPS 204 Algorithm 3 would, its hint classes are derived from `u` by
/// (2.2) and tied to the signature's own hint bits, and the exact witness
/// `(z, a, b, s, v, sigma, w1)` is what the prover commits. Nothing is
/// committed for a refused record.
pub fn witnesses(records: &[Record], signatures: &[SignatureBytes]) -> Result<Vec<Witness>, Error> {
    if records.len() != signatures.len() {
        return Err(StatementMismatch::RecordCount {
            expected: records.len(),
            actual: signatures.len(),
        }
        .into());
    }
    let derive = |(index, (record, signature)): (usize, (&Record, &SignatureBytes))| {
        let public = record.decoded();
        let mu = public.message_representative(record.message());
        exact_witness_from_decoded(&public, &mu, signature)
            .map_err(|source| record_error(index, source))
    };
    #[cfg(feature = "parallel")]
    {
        records
            .par_iter()
            .zip(signatures)
            .enumerate()
            .map(derive)
            .collect()
    }
    #[cfg(not(feature = "parallel"))]
    {
        records
            .iter()
            .zip(signatures)
            .enumerate()
            .map(derive)
            .collect()
    }
}

/// The prover's own check of every Boolean-level identity of Section 4
/// against the targets it will be held to. A witness that fails here could
/// only yield a rejected proof.
pub(super) fn check_witnesses(
    derived: &[DerivedRecord],
    witnesses: &[Witness],
) -> Result<(), Error> {
    let check = |(index, (derived, witness)): (usize, (&DerivedRecord, &Witness))| {
        check_witness(&derived.public, &derived.t, &witness.w1_bytes, witness)
            .map_err(|source| record_error(index, source))
    };
    #[cfg(feature = "parallel")]
    {
        derived
            .par_iter()
            .zip(witnesses)
            .enumerate()
            .map(check)
            .collect()
    }
    #[cfg(not(feature = "parallel"))]
    {
        derived
            .iter()
            .zip(witnesses)
            .enumerate()
            .try_for_each(check)
    }
}
