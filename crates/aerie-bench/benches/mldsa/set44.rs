//! The roundtrip rows against ML-DSA-44.

use aerie_mldsa_native::mldsa44 as native;
use aerie_prover::mldsa44 as prover;

#[path = "suite.rs"]
mod suite;

pub use suite::run;
