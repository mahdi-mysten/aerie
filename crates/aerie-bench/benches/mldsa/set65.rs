//! The roundtrip rows against ML-DSA-65.

use aerie_mldsa_native::mldsa65 as native;
use aerie_prover::mldsa65 as prover;

#[path = "suite.rs"]
mod suite;

pub use suite::run;
