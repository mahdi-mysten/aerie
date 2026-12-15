//! The native differential suite of `tests/suite` against ML-DSA-44.
#![cfg(feature = "signer")]

use aerie_mldsa_native::mldsa44 as native;

#[path = "suite/mod.rs"]
mod suite;
