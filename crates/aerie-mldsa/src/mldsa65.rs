//! ML-DSA-65 aggregate, `specs/mldsa.md` wire v1: the verifier and the
//! protocol the prover shares with it.
//!
//! The source of `protocol/` compiled against
//! [`aerie_mldsa_native::mldsa65`]: the parameter set fixes the number of
//! digit tables, the stage-three instances and the Akita catalog row, and
//! nothing else differs. The types of this module are distinct from the
//! other parameter set's, so a setup, record or proof of one cannot be
//! handed to the other; the parameter-set byte of the wire header and of
//! the transcript instance binds the same choice inside the proof.

pub use aerie_mldsa_native::mldsa65 as native;

#[path = "protocol/mod.rs"]
mod protocol;

pub use protocol::setup::VerifierSetup;
pub use protocol::statement::{Record, SignerSet};
pub use protocol::verify::{verify, VerifyMetrics};
pub use protocol::{
    Shape, COEFFICIENT_VARS, MAX_RECORDS, PARAMETER_SET, PROTOCOL_DOMAIN, SOURCE_COUNT, WIRE_MAGIC,
    WIRE_VERSION,
};

/// The protocol modules, for the prover crate, the fuzz targets and
/// adversarial tests. Unsupported internal API: it changes without notice
/// and is absent from the default build.
#[cfg(feature = "internals")]
pub mod internals {
    pub use super::protocol::{
        setup, stage1, stage2, stage3, statement, transcript, verify, weights, wire, Config,
    };
}
