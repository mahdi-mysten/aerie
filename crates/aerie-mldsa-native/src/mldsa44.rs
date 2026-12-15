//! ML-DSA-44 (FIPS 204 Table 1, security category 2).

/// The row of FIPS 204 Table 1 the shared modules are compiled against.
pub mod set {
    /// The FIPS 204 name of the parameter set.
    pub const NAME: &str = "ML-DSA-44";
    /// The parameter-set byte of the wire header and the transcript.
    pub const PARAMETER_SET: u8 = 44;
    /// Rows of `A` and length of `t1`, `w1`, `u`, `v`.
    pub const K: usize = 4;
    /// Columns of `A` and length of `z`.
    pub const L: usize = 4;
    /// Secret coefficient range `eta`.
    pub const ETA: i32 = 2;
    /// Hamming weight `tau` of the challenge polynomial.
    pub const TAU: i32 = 39;
    /// `log2 gamma1`.
    pub const GAMMA1_BITS: u32 = 17;
    /// `gamma2 = (q - 1) / 88`.
    pub const GAMMA2_DIVISOR: i32 = 88;
    /// Maximum number of ones in the hint, `omega`.
    pub const OMEGA: i32 = 80;
    /// Bytes of `c_tilde`, `lambda / 4` with `lambda = 128`.
    pub const C_TILDE_BYTES: usize = 32;
    /// Base-16 digits of the quotient family `V`: the worst accepted
    /// `|v|` is 67,068,408, below `2^27` (`specs/mldsa.md` Section 3).
    pub const V_DIGITS: usize = 7;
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
pub(crate) use mysten_mldsa_native_rs::mldsa44 as wrapper;

pub use codec::{DecodedSignature, PublicKeyBytes, SignatureBytes, W1Bytes};
pub use digits::{digit_tables, Family, SOURCE_COUNT};
pub use error::{Error, Result};
pub use hint::{indicators, Indicators};
pub use relation::{
    check_witness, decode_public, exact_witness, exact_witness_from_decoded, verifier_targets,
    verifier_targets_from_parts, DecodedPublicKey, VerifierTargets, Witness,
};

const _: () = assert!(params::PUBLIC_KEY_BYTES == 1_312);
const _: () = assert!(params::SIGNATURE_BYTES == 2_420);
const _: () = assert!(params::W1_BYTES == 768 && params::W1_BITS == 6);
const _: () = assert!(params::W1_VALUES == 44 && params::W1_WIRE_BYTES == 704);
const _: () = assert!(params::GAMMA2 == 95_232 && params::TWO_GAMMA2 == 190_464);
const _: () = assert!(params::BETA == 78);
const _: () = assert!(params::Z_INFINITY_BOUND == 130_994 && params::Z_B == 130_993);
const _: () = assert!(params::U_INFINITY_BOUND == 190_465);
// Z, Zbar, A and B 20 each, S 4, V 28, Sigma 2.
const _: () = assert!(SOURCE_COUNT == 114);
const _: () = assert!(Family::V.first_source() == 84 && Family::Sigma.first_source() == 112);
const _: () = assert!(Family::Z.offset() == 428_247 && Family::A.offset() == 559_240);
const _: () = assert!(Family::V.offset() == 8_947_848);
const _: () = assert!(Family::V.lower() == -(1 << 27) && Family::V.upper() == (1 << 27) - 1);
