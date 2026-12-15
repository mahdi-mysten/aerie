//! ML-DSA-65 (FIPS 204 Table 1, security category 3).

/// The row of FIPS 204 Table 1 the shared modules are compiled against.
pub mod set {
    /// The FIPS 204 name of the parameter set.
    pub const NAME: &str = "ML-DSA-65";
    /// The parameter-set byte of the wire header and the transcript.
    pub const PARAMETER_SET: u8 = 65;
    /// Rows of `A` and length of `t1`, `w1`, `u`, `v`.
    pub const K: usize = 6;
    /// Columns of `A` and length of `z`.
    pub const L: usize = 5;
    /// Secret coefficient range `eta`.
    pub const ETA: i32 = 4;
    /// Hamming weight `tau` of the challenge polynomial.
    pub const TAU: i32 = 49;
    /// `log2 gamma1`.
    pub const GAMMA1_BITS: u32 = 19;
    /// `gamma2 = (q - 1) / 32`.
    pub const GAMMA2_DIVISOR: i32 = 32;
    /// Maximum number of ones in the hint, `omega`.
    pub const OMEGA: i32 = 55;
    /// Bytes of `c_tilde`, `lambda / 4` with `lambda = 192`.
    pub const C_TILDE_BYTES: usize = 48;
    /// Base-16 digits of the quotient family `V`: the worst accepted
    /// `|v|` is 335,418,200, above `2^27` and below `2^31`
    /// (`specs/mldsa.md` Section 3).
    pub const V_DIGITS: usize = 8;
}

#[path = "codec.rs"]
pub mod codec;
#[path = "digits.rs"]
pub mod digits;
#[path = "error.rs"]
pub mod error;
#[path = "hash.rs"]
pub mod hash;
#[path = "hint.rs"]
pub mod hint;
#[path = "params.rs"]
pub mod params;
#[path = "relation.rs"]
pub mod relation;
#[path = "ring.rs"]
pub mod ring;
#[cfg(feature = "signer")]
#[path = "signer.rs"]
pub mod signer;

#[cfg(feature = "signer")]
pub(crate) use mysten_mldsa_native_rs::mldsa65 as wrapper;

pub use codec::{DecodedSignature, PublicKeyBytes, SignatureBytes, W1Bytes};
pub use digits::{digit_tables, Family, SOURCE_COUNT};
pub use error::{Error, Result};
pub use hint::{indicators, Indicators};
pub use relation::{
    check_witness, decode_public, exact_witness, exact_witness_from_decoded, verifier_targets,
    verifier_targets_from_parts, DecodedPublicKey, VerifierTargets, Witness,
};

const _: () = assert!(params::PUBLIC_KEY_BYTES == 1_952);
const _: () = assert!(params::SIGNATURE_BYTES == 3_309);
const _: () = assert!(params::W1_BYTES == 768 && params::W1_BITS == 4);
const _: () = assert!(params::W1_VALUES == 16 && params::W1_WIRE_BYTES == 768);
const _: () = assert!(params::GAMMA2 == 261_888 && params::TWO_GAMMA2 == 523_776);
const _: () = assert!(params::BETA == 196);
const _: () = assert!(params::Z_INFINITY_BOUND == 524_092 && params::Z_B == 524_091);
const _: () = assert!(params::U_INFINITY_BOUND == 523_777);
// Z and Zbar 25 each, A and B 30 each, S 6, V 48, Sigma 2.
const _: () = assert!(SOURCE_COUNT == 166);
const _: () = assert!(Family::V.first_source() == 116 && Family::Sigma.first_source() == 164);
const _: () = assert!(Family::Z.offset() == 35_149 && Family::A.offset() == 559_240);
const _: () = assert!(Family::V.offset() == 143_165_576);
const _: () = assert!(Family::V.lower() == i32::MIN && Family::V.upper() == i32::MAX);
