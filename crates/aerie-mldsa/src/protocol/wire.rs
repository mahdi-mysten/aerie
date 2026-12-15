//! The v1 byte format of Section 6.
//!
//! `magic (16) || LE16(version) || parameter-set byte || LE64(N) ||
//! LE64(N*) || packed w1 blocks || commitment (256) || stage-one rounds and
//! terminals || stage-two rounds and terminals || stage-three rounds and
//! terminals || work nonces || LE64(len) || Akita opening`. Every `K`
//! element is its two canonical LE64 limbs and every nonce is canonical
//! LEB128 in its scheduled range; a non-canonical value or a short buffer is
//! a malformed proof, never a rejection. The record count is bounded before
//! anything is sized from it, and every other count is fixed by the shape,
//! so a frame with another count fails as a short or long buffer before any
//! arithmetic. One byte string decodes to at most one proof and one proof
//! encodes to exactly one byte string.

use super::native::params::W1_WIRE_BYTES;
use super::native::W1Bytes;
use akita_serialization::{AkitaDeserialize, Compress, Validate};
use akita_types::Commitment;
use jolt_field::{CanonicalEncoding as _, ExtField as _, Zero as _};

use super::stage1::Stage1Proof;
use super::stage2::Stage2Proof;
use super::stage3::Stage3Proof;
use super::transcript::take_work;
use super::{Shape, MAX_RECORDS, PARAMETER_SET, SOURCE_COUNT, WIRE_MAGIC, WIRE_VERSION};
use aerie_falcon::error::{AggregationError as Error, MalformedProof};
use aerie_falcon::substrate::{BaseField, OpeningField as E};

/// Bytes of the serialized commitment: Akita's compressed group commitment,
/// 32 coefficients of 8 bytes under the pinned epoch.
pub const COMMITMENT_BYTES: usize = akita_params::COMPRESSION_TARGET_BYTES;
pub const COMMITMENT_COEFFICIENTS: usize =
    aerie_falcon::protocol::pcs::COMPRESSED_COMMITMENT_COEFFICIENTS;
const _: () = assert!(COMMITMENT_BYTES == 8 * COMMITMENT_COEFFICIENTS);
/// Magic, version, the parameter-set byte and the two record counts.
pub const HEADER_BYTES: usize = WIRE_MAGIC.len() + 2 + 1 + 16;
/// Offset of the parameter-set byte.
#[cfg(feature = "internals")]
pub const PARAMETER_SET_OFFSET: usize = WIRE_MAGIC.len() + 2;
const ELEMENT_BYTES: usize = 16;
/// Terminal counts of Section 6: two stage-one claims, one stage-two range
/// image and one stage-three opening per source.
pub const STAGE1_TERMINALS: usize = 2 * SOURCE_COUNT;
pub const STAGE2_TERMINALS: usize = SOURCE_COUNT;
pub const STAGE3_TERMINALS: usize = SOURCE_COUNT;

/// The decoded proof.
pub struct Proof {
    pub shape: Shape,
    pub w1: Vec<W1Bytes>,
    pub commitment: Vec<u8>,
    pub stage1: Stage1Proof,
    pub stage2: Stage2Proof,
    pub stage3: Stage3Proof,
    /// The PIOP work nonces, in site order.
    pub work: Vec<u8>,
    pub pcs: Vec<u8>,
}

/// Where the bytes of a proof go, in bytes.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ByteBreakdown {
    /// The revealed `w1` blocks.
    pub w1: usize,
    /// Header, commitment payload, the three stages and the work nonces.
    pub piop: usize,
    /// Length prefix and the Akita opening.
    pub pcs: usize,
    pub total: usize,
}

impl ByteBreakdown {
    #[must_use]
    pub fn of(shape: Shape, work_len: usize, pcs_len: usize) -> Self {
        let rounds = shape.rounds();
        let elements = rounds * 3
            + STAGE1_TERMINALS
            + rounds * 4
            + STAGE2_TERMINALS
            + rounds * 3
            + STAGE3_TERMINALS;
        let w1 = shape.records * W1_WIRE_BYTES;
        let piop = HEADER_BYTES + COMMITMENT_BYTES + elements * ELEMENT_BYTES + work_len;
        let pcs = 8 + pcs_len;
        Self {
            w1,
            piop,
            pcs,
            total: w1 + piop + pcs,
        }
    }
}

#[cfg(feature = "internals")]
fn write_elements(buffer: &mut Vec<u8>, values: &[E]) {
    for value in values {
        for limb in value.to_base_vec() {
            buffer.extend_from_slice(&limb.to_canonical_u64().to_le_bytes());
        }
    }
}

#[cfg(feature = "internals")]
#[must_use]
pub fn encode(proof: &Proof) -> Vec<u8> {
    let breakdown = ByteBreakdown::of(proof.shape, proof.work.len(), proof.pcs.len());
    let mut bytes = Vec::with_capacity(breakdown.total);
    bytes.extend_from_slice(WIRE_MAGIC);
    bytes.extend_from_slice(&WIRE_VERSION.to_le_bytes());
    bytes.push(PARAMETER_SET);
    bytes.extend_from_slice(&(proof.shape.records as u64).to_le_bytes());
    bytes.extend_from_slice(&(proof.shape.padded as u64).to_le_bytes());
    for w1 in &proof.w1 {
        bytes.extend_from_slice(&w1.to_wire());
    }
    bytes.extend_from_slice(&proof.commitment);
    for round in &proof.stage1.rounds {
        write_elements(&mut bytes, round);
    }
    write_elements(
        &mut bytes,
        &super::stage1::flat_claims(&proof.stage1.claims),
    );
    for round in &proof.stage2.rounds {
        write_elements(&mut bytes, round);
    }
    write_elements(&mut bytes, &proof.stage2.images);
    for round in &proof.stage3.rounds {
        write_elements(&mut bytes, round);
    }
    write_elements(&mut bytes, &proof.stage3.openings);
    bytes.extend_from_slice(&proof.work);
    bytes.extend_from_slice(&(proof.pcs.len() as u64).to_le_bytes());
    bytes.extend_from_slice(&proof.pcs);
    debug_assert_eq!(bytes.len(), breakdown.total);
    bytes
}

struct Reader<'a> {
    bytes: &'a [u8],
}

impl<'a> Reader<'a> {
    fn take(&mut self, len: usize) -> Result<&'a [u8], Error> {
        if self.bytes.len() < len {
            return Err(MalformedProof::Truncated.into());
        }
        let (head, tail) = self.bytes.split_at(len);
        self.bytes = tail;
        Ok(head)
    }

    fn u64(&mut self) -> Result<u64, Error> {
        let bytes = self.take(8)?;
        Ok(u64::from_le_bytes(bytes.try_into().expect("eight bytes")))
    }

    fn element(&mut self) -> Result<E, Error> {
        let bytes = self.take(ELEMENT_BYTES)?;
        let limb = |bytes: &[u8]| {
            BaseField::from_bytes_le_checked(bytes).ok_or(Error::MalformedProof(
                MalformedProof::NonCanonicalFieldElement,
            ))
        };
        Ok(E::from_base_slice(&[
            limb(&bytes[..8])?,
            limb(&bytes[8..])?,
        ]))
    }

    fn elements(&mut self, count: usize) -> Result<Vec<E>, Error> {
        (0..count).map(|_| self.element()).collect()
    }

    fn array<const WIDTH: usize>(&mut self) -> Result<[E; WIDTH], Error> {
        let mut values = [E::zero(); WIDTH];
        for value in &mut values {
            *value = self.element()?;
        }
        Ok(values)
    }

    fn rounds<const WIDTH: usize>(&mut self, count: usize) -> Result<Vec<[E; WIDTH]>, Error> {
        (0..count).map(|_| self.array::<WIDTH>()).collect()
    }
}

/// Decode the proof frame. The commitment payload is parsed here so a
/// malformed one fails before any derivation; its bytes stay verbatim for
/// the transcript.
pub fn decode(bytes: &[u8]) -> Result<Proof, Error> {
    let mut reader = Reader { bytes };
    if reader.take(WIRE_MAGIC.len())? != WIRE_MAGIC {
        return Err(MalformedProof::Magic.into());
    }
    let version = reader.take(2)?;
    let version = u16::from_le_bytes([version[0], version[1]]);
    if version != WIRE_VERSION {
        return Err(MalformedProof::UnknownVersion { version }.into());
    }
    // A proof of the other parameter set is refused here, before its
    // differently sized blocks are read as this set's.
    let parameter_set = reader.take(1)?[0];
    if parameter_set != PARAMETER_SET {
        return Err(MalformedProof::UnknownParameterSet { parameter_set }.into());
    }
    let records = reader.u64()?;
    let padded = reader.u64()?;
    let (Ok(records), Ok(padded)) = (usize::try_from(records), usize::try_from(padded)) else {
        return Err(MalformedProof::InvalidRecordCount {
            records: MAX_RECORDS + 1,
        }
        .into());
    };
    if records == 0 || records > MAX_RECORDS {
        return Err(MalformedProof::InvalidRecordCount { records }.into());
    }
    let shape = Shape::with_padded(records, padded)
        .map_err(|_| MalformedProof::InvalidRecordCount { records: padded })?;
    let rounds = shape.rounds();
    let w1 = (0..records)
        .map(|_| {
            // `from_wire` refuses a pair outside `[0, m^2)`, so a block
            // has one preimage: the verifier hashes `w1Encode` of it and
            // proves against its decoded values.
            W1Bytes::from_wire(reader.take(W1_WIRE_BYTES)?)
                .map_err(|_| Error::MalformedProof(MalformedProof::NonCanonicalEncoding))
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let commitment = reader.take(COMMITMENT_BYTES)?.to_vec();
    parse_commitment(&commitment)?;
    let stage1 = Stage1Proof {
        rounds: reader.rounds::<3>(rounds)?,
        claims: reader
            .elements(STAGE1_TERMINALS)?
            .as_chunks::<2>()
            .0
            .to_vec(),
    };
    let stage2 = Stage2Proof {
        rounds: reader.rounds::<4>(rounds)?,
        images: reader.elements(STAGE2_TERMINALS)?,
    };
    let stage3 = Stage3Proof {
        rounds: reader.rounds::<3>(rounds)?,
        openings: reader.elements(STAGE3_TERMINALS)?,
    };
    let work = take_work(&mut reader.bytes, shape)?.to_vec();
    let pcs_len = usize::try_from(reader.u64()?)
        .map_err(|_| Error::MalformedProof(MalformedProof::LengthOverflow))?;
    let pcs = reader.take(pcs_len)?.to_vec();
    if !reader.bytes.is_empty() {
        return Err(MalformedProof::TrailingBytes.into());
    }
    Ok(Proof {
        shape,
        w1,
        commitment,
        stage1,
        stage2,
        stage3,
        work,
        pcs,
    })
}

/// The commitment the opening claims name, from its payload bytes.
pub fn parse_commitment(payload: &[u8]) -> Result<Commitment<BaseField>, Error> {
    let mut reader = payload;
    let commitment = Commitment::<BaseField>::deserialize_with_mode(
        &mut reader,
        Compress::Yes,
        Validate::Yes,
        &COMMITMENT_COEFFICIENTS,
    )
    .map_err(|_| Error::MalformedProof(MalformedProof::CommitmentShape))?;
    if !reader.is_empty() {
        return Err(MalformedProof::CommitmentShape.into());
    }
    Ok(commitment)
}
