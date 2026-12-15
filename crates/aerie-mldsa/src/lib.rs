//! Verifier and common protocol of the experimental Aerie ML-DSA aggregate
//! (`specs/mldsa.md`), for ML-DSA-44 and ML-DSA-65.
//!
//! [`mldsa44::verify`] and [`mldsa65::verify`] check one aggregate proof
//! against the public keys and messages of a batch of at most 256 records.
//! This crate holds no prover code and depends on no prover crate; proofs
//! are made by `aerie-prover` under its `mldsa` feature. An aggregate
//! covers one parameter set. The proof shows that a valid signature exists
//! for every record and does not bind signature bytes, so a caller that
//! counts signers must reject duplicate public keys itself.

pub use aerie_falcon::{
    AggregationError, BackendError, MalformedProof, RejectionStage, StatementError,
    StatementMismatch, UnsupportedBatch,
};

// Both roots compile `protocol/` on purpose, once per parameter set;
// `duplicate_mod` is allowed for these two modules only.
#[allow(clippy::duplicate_mod)]
pub mod mldsa44;
#[allow(clippy::duplicate_mod)]
pub mod mldsa65;
