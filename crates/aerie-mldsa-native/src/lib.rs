//! Native ML-DSA (FIPS 204) handling for Aerie's experimental aggregate.
//!
//! This crate owns everything `specs/mldsa.md` has the prover and the
//! verifier compute outside the proof: the fixed-size byte codecs, the
//! SHAKE derivations, `ExpandA`, the NTT, `SampleInBall`, `Decompose` and
//! `UseHint`, `w1Encode`, the public targets `T` of Section 2, the hint
//! class table (2.2)-(2.3), the exact witness `(z, a, b, s, v, sigma)` with
//! its native check at the Boolean level of Section 4, and the balanced
//! base-16 digit encoding (3.1) with the per-family windows and the padded
//! witness of Section 3.
//!
//! [`mldsa44`] and [`mldsa65`] are the same source compiled against two rows
//! of FIPS 204 Table 1, the way the reference implementations build their
//! parameter sets. Each root holds its row in a `set` module and
//! instantiates the shared modules, so the types of the two sets are
//! distinct and a key, signature or witness of one cannot be handed to the
//! other.
//!
//! Nothing here is constant time: every input is a public key, a message or
//! a signature. The `signer` feature pulls the Mysten `mldsa-native` wrapper
//! for honest fixtures and as the oracle of the differential tests.

// Both roots load the same files on purpose, one compilation per row of FIPS
// 204 Table 1. `duplicate_mod` exists to catch that when it is an accident,
// so it is allowed here and nowhere else in the crate.
#[allow(clippy::duplicate_mod)]
pub mod mldsa44;
#[allow(clippy::duplicate_mod)]
pub mod mldsa65;
