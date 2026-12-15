//! Experimental ML-DSA-65 aggregation, `specs/mldsa.md` wire v1: the
//! prover, with the verifier of `aerie_mldsa::mldsa65` re-exported.
//!
//! The prover of `mldsa/` compiled against
//! [`aerie_mldsa_native::mldsa65`]: the parameter set fixes the number of
//! digit tables, the stage-three instances and the Akita catalog row, and
//! nothing else differs. The types of this module are distinct from the
//! other parameter set's, so a setup, record or proof of one cannot be
//! handed to the other; the parameter-set byte of the wire header and of
//! the transcript instance binds the same choice inside the proof.

pub(crate) use aerie_mldsa::mldsa65 as shared;
pub(crate) use aerie_mldsa_native::mldsa65 as native;

/// Length, SHAKE256-256 of the bytes before the Akita opening and
/// SHAKE256-256 of the whole proof, for the two-record honest fixture of
/// seed `0x601d` (`proof_bytes_match_the_golden_vector`).
#[cfg(test)]
const GOLDEN_VECTOR: (usize, &str, &str) = (
    83_951,
    "38667af883b1149649bb6a356bea56f9a5ee3303416c275f73c37b3c6beb19d1",
    "8871432c98ad845b1c86ca4fdab863fef1eccb437bdfbf1f9973d55f4285252a",
);

#[path = "mldsa/mod.rs"]
mod aggregate;

pub use aggregate::*;
