//! Records, signer sets, the native per-record derivation and the instance
//! record.
//!
//! A record is a public key and a message. The prover adds the signer's
//! `w1` through the witness, the verifier reads it from the proof; from
//! there both sides derive the same public `A`, `T` and class indicators
//! (Section 2), so the derivation lives here once. A [`SignerSet`] caches
//! step 1 of that derivation for keys that sign repeatedly; a record that
//! names a set key proves and verifies byte for byte like one with the raw
//! key bytes.

use std::sync::Arc;

use super::native::{
    decode_public, indicators,
    params::{K, N},
    ring::PolyVecK,
    verifier_targets_from_parts, DecodedPublicKey, Indicators, PublicKeyBytes, W1Bytes,
};
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use shake::{ExtendableOutput, Update, XofReader};

use super::{Shape, PARAMETER_SET, PROTOCOL_DOMAIN, SOURCE_COUNT, WIRE_VERSION};
use aerie_falcon::error::{AggregationError as Error, StatementMismatch};

/// How a record names its key: the raw bytes, decoded when the record is
/// derived, or a key a [`SignerSet`] decoded once.
#[derive(Clone, Debug)]
enum Key {
    Raw(Box<PublicKeyBytes>),
    Set(Arc<DecodedPublicKey>),
}

/// One aggregated record: the public key and the signed message.
#[derive(Clone, Debug)]
pub struct Record {
    key: Key,
    message: Vec<u8>,
}

impl Record {
    /// A record with the raw key bytes.
    #[must_use]
    pub fn new(public_key: PublicKeyBytes, message: Vec<u8>) -> Self {
        Self {
            key: Key::Raw(Box::new(public_key)),
            message,
        }
    }

    /// Parse the key bytes; the message is any byte string.
    pub fn parse(public_key: &[u8], message: &[u8]) -> Result<Self, Error> {
        let public_key = PublicKeyBytes::parse(public_key).map_err(Error::backend)?;
        Ok(Self::new(public_key, message.to_vec()))
    }

    /// The key bytes, whichever way the record names its key.
    #[must_use]
    pub fn public_key(&self) -> &PublicKeyBytes {
        match &self.key {
            Key::Raw(bytes) => bytes,
            Key::Set(decoded) => &decoded.bytes,
        }
    }

    #[must_use]
    pub fn message(&self) -> &[u8] {
        &self.message
    }

    /// The decoded key: the set's cached decode, or `ExpandA` now.
    #[must_use]
    pub fn decoded(&self) -> Arc<DecodedPublicKey> {
        match &self.key {
            Key::Raw(bytes) => Arc::new(decode_public(bytes)),
            Key::Set(decoded) => Arc::clone(decoded),
        }
    }
}

/// Two records are the same statement when their key bytes and messages
/// agree; whether the key came through a set is not part of the statement.
impl PartialEq for Record {
    fn eq(&self, other: &Self) -> bool {
        self.public_key() == other.public_key() && self.message == other.message
    }
}

impl Eq for Record {}

/// Public keys decoded once (`ExpandA`, the centered `A`, `t1 2^d`, `tr`)
/// for records that name their key by index (Section 2, signer sets).
#[derive(Clone, Debug)]
pub struct SignerSet {
    keys: Vec<Arc<DecodedPublicKey>>,
}

impl SignerSet {
    /// Decode every key. `ExpandA` dominates, so the keys run in parallel.
    #[must_use]
    pub fn new(keys: &[PublicKeyBytes]) -> Self {
        let decode = |key: &PublicKeyBytes| Arc::new(decode_public(key));
        #[cfg(feature = "parallel")]
        let keys = keys.par_iter().map(decode).collect();
        #[cfg(not(feature = "parallel"))]
        let keys = keys.iter().map(decode).collect();
        Self { keys }
    }

    /// Number of keys in the set.
    #[must_use]
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// The key bytes of signer `index`, or `None` if the set has no such
    /// signer.
    #[must_use]
    pub fn key(&self, index: usize) -> Option<&PublicKeyBytes> {
        self.keys.get(index).map(|key| &key.bytes)
    }

    /// The record of `message` under signer `index`, or `None` if the set has
    /// no such signer. Signer indices come from the object being verified, so
    /// an index outside the set is an input to refuse, not a caller bug.
    #[must_use]
    pub fn record(&self, index: usize, message: Vec<u8>) -> Option<Record> {
        let key = Key::Set(Arc::clone(self.keys.get(index)?));
        Some(Record { key, message })
    }
}

/// What both roles derive from one record and its revealed `w1` (Section 2
/// steps 1 to 5): the decoded key with the centered matrix `A`, the centered
/// target vector `T`, and the class indicators `(e, e_top)` of every
/// coefficient, cell `kappa * 256 + j`, from which both form the public
/// tables (4.0).
pub struct DerivedRecord {
    pub public: Arc<DecodedPublicKey>,
    pub t: PolyVecK,
    pub indicators: [Indicators; K * N],
}

/// Derive every live record. `ExpandA` and the SHAKE chain dominate, so the
/// records run in parallel; a set record skips `ExpandA`.
#[must_use]
pub fn derive_records(records: &[Record], w1: &[W1Bytes]) -> Vec<DerivedRecord> {
    debug_assert_eq!(records.len(), w1.len());
    let derive = |(record, w1): (&Record, &W1Bytes)| {
        let public = record.decoded();
        let mu = public.message_representative(&record.message);
        let targets = verifier_targets_from_parts(&public.t1_2d, &mu, w1);
        DerivedRecord {
            public,
            t: targets.t,
            indicators: indicators(w1),
        }
    };
    #[cfg(feature = "parallel")]
    {
        records.par_iter().zip(w1).map(derive).collect()
    }
    #[cfg(not(feature = "parallel"))]
    {
        records.iter().zip(w1).map(derive).collect()
    }
}

/// `SHAKE256(domain || "/records" || parameter set || LE64(N) || for each
/// record: pk || LE64(|m|) || m || w1, 32)`, the statement of Section 6.
/// The prefix has a fixed length and every other field is fixed-size or
/// length-prefixed, so the input parses one way. A set record contributes
/// its key bytes, so the digest does not depend on how the key was named.
#[must_use]
pub fn records_digest(records: &[Record], w1: &[W1Bytes]) -> [u8; 32] {
    debug_assert_eq!(records.len(), w1.len());
    let mut hasher = shake::Shake256::default();
    hasher.update(PROTOCOL_DOMAIN);
    hasher.update(b"/records");
    hasher.update(&[PARAMETER_SET]);
    hasher.update(&(records.len() as u64).to_le_bytes());
    for (record, w1) in records.iter().zip(w1) {
        hasher.update(record.public_key().as_bytes());
        hasher.update(&(record.message.len() as u64).to_le_bytes());
        hasher.update(&record.message);
        hasher.update(w1.as_bytes());
    }
    let mut digest = [0; 32];
    hasher.finalize_xof().read(&mut digest);
    digest
}

/// Bytes of the instance record.
pub const INSTANCE_BYTES: usize = 2 + 1 + 4 * 8 + 4 * 32;

/// The canonical instance record, the first thing the transcript absorbs:
/// `LE16(wire version) || parameter-set byte || LE64(N) || LE64(N*) ||
/// LE64(SOURCE_COUNT) || LE64(physical variables) || records digest ||
/// setup-seed digest || catalog digest || catalog-row digest`.
///
/// The first six fields fix the shape, hence the event plan and every work
/// difficulty. The three identities fix the commitment key and the opening
/// schedule. The records digest fixes the statement: the signer set, the
/// messages and the revealed `w1`.
#[must_use]
pub fn instance_record(
    shape: Shape,
    records: &[u8; 32],
    identities: &[[u8; 32]; 3],
) -> [u8; INSTANCE_BYTES] {
    let mut out = Vec::with_capacity(INSTANCE_BYTES);
    out.extend_from_slice(&WIRE_VERSION.to_le_bytes());
    out.push(PARAMETER_SET);
    for field in [
        shape.records,
        shape.padded,
        SOURCE_COUNT,
        shape.physical_vars(),
    ] {
        out.extend_from_slice(&(field as u64).to_le_bytes());
    }
    out.extend_from_slice(records);
    for identity in identities {
        out.extend_from_slice(identity);
    }
    out.try_into().expect("the record has a fixed size")
}

/// The batch the proof claims must be the batch the caller holds.
pub fn check_batch(shape: Shape, records: &[Record]) -> Result<(), Error> {
    if records.len() != shape.records {
        return Err(StatementMismatch::RecordCount {
            expected: records.len(),
            actual: shape.records,
        }
        .into());
    }
    Ok(())
}
