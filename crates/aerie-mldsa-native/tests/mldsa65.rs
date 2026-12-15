//! The native differential suite of `tests/suite` against ML-DSA-65.
#![cfg(feature = "signer")]

use aerie_mldsa_native::mldsa65 as native;

#[path = "suite/mod.rs"]
mod suite;
