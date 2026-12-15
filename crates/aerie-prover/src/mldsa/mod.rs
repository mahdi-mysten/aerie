//! ML-DSA aggregation, `specs/mldsa.md` wire v1: the prover, compiled once
//! per parameter set by `crate::mldsa44` and `crate::mldsa65`. `shared` is
//! the matching instantiation of the verifier crate `aerie-mldsa`, which
//! owns the statement, the transcript, the wire format and the verifier;
//! `native` is the matching instantiation of `aerie-mldsa-native`.
//!
//! This half builds the digit tables of Section 3 from checked witnesses,
//! commits them as one Akita group, runs the three sumcheck stages and
//! opens the group once. The module re-exports the verifier's surface, so
//! one path serves callers that prove and verify. Tests need the honest
//! fixtures of `aerie-mldsa-native/signer`:
//! `cargo test -p aerie-prover --release --features mldsa,aerie-mldsa-native/signer mldsa`.

pub(crate) use super::native;
pub(crate) use super::shared;
pub(crate) use shared::internals::{statement, transcript, wire, Config};

mod commit;
pub mod prove;
pub mod setup;
mod stage1;
mod stage2;
mod stage3;
mod tables;
#[cfg(test)]
mod tests;
mod weights;
mod witness;

pub use prove::{prove, ProveMetrics};
pub use setup::ProverSetup;
pub use shared::{
    verify, Record, Shape, SignerSet, VerifierSetup, VerifyMetrics, COEFFICIENT_VARS, MAX_RECORDS,
    PARAMETER_SET, PROTOCOL_DOMAIN, SOURCE_COUNT, WIRE_MAGIC, WIRE_VERSION,
};
pub use witness::{witnesses, RecordError};
