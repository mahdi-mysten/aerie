//! Experimental ML-DSA-44 aggregation, `specs/mldsa.md` wire v1: the
//! prover, with the verifier of `aerie_mldsa::mldsa44` re-exported.
//!
//! The prover of `mldsa/` compiled against
//! [`aerie_mldsa_native::mldsa44`]: the parameter set fixes the number of
//! digit tables, the stage-three instances and the Akita catalog row, and
//! nothing else differs. The types of this module are distinct from the
//! other parameter set's, so a setup, record or proof of one cannot be
//! handed to the other; the parameter-set byte of the wire header and of
//! the transcript instance binds the same choice inside the proof.

pub(crate) use aerie_mldsa::mldsa44 as shared;
pub(crate) use aerie_mldsa_native::mldsa44 as native;

/// Length, SHAKE256-256 of the bytes before the Akita opening and
/// SHAKE256-256 of the whole proof, for the two-record honest fixture of
/// seed `0x601d` (`proof_bytes_match_the_golden_vector`).
#[cfg(test)]
const GOLDEN_VECTOR: (usize, &str, &str) = (
    79_784,
    "80a3b16710d298a0dd8de80323018328e3a7ce8e4a7d79e2514d553de23f8360",
    "cd6fc8d97c0fcc1f20192761a5116ff072c413d33ecbc1b7368222c30bde0251",
);

#[path = "mldsa/mod.rs"]
mod aggregate;

pub use aggregate::*;
