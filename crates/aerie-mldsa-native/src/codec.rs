//! Fixed-size ML-DSA-65 byte strings and the FIPS 204 codecs on them.
//!
//! Parsing is strict where the standard leaves room: a [`SignatureBytes`]
//! exists only if its hint block passes the `HintBitUnpack` checks
//! (Algorithm 21), so decoding afterwards cannot fail. Public keys and
//! `w1` encodings have no malformed strings beyond their length.

use super::{
    error::{Error, Result},
    params::{
        C_TILDE_BYTES, GAMMA1, GAMMA2, HINT_BYTES, K, L, N, OMEGA, PUBLIC_KEY_BYTES, Q, RHO_BYTES,
        SIGNATURE_BYTES, T1_POLY_BYTES, W1_BITS, W1_BYTES, W1_PAIR_BITS, W1_POLY_BYTES, W1_VALUES,
        W1_WIRE_BYTES, W1_WIRE_POLY_BYTES, Z_BITS, Z_POLY_BYTES,
    },
    ring::{reduce, Poly, PolyVecK, PolyVecL},
};

/// `rho || t1`, FIPS 204 Algorithm 22 output.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PublicKeyBytes([u8; PUBLIC_KEY_BYTES]);

impl PublicKeyBytes {
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        bytes.try_into().map(Self).map_err(|_| Error::Length {
            kind: "public key",
            actual: bytes.len(),
            expected: PUBLIC_KEY_BYTES,
        })
    }

    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; PUBLIC_KEY_BYTES] {
        &self.0
    }

    /// The public seed `rho`.
    #[must_use]
    pub fn rho(&self) -> &[u8; RHO_BYTES] {
        self.0[..RHO_BYTES].try_into().expect("fixed prefix")
    }

    /// `t1` of Algorithm 23 (`pkDecode`): `k` polynomials of 10-bit
    /// coefficients, `SimpleBitUnpack` with `b = 2^10 - 1`.
    #[must_use]
    pub fn t1(&self) -> PolyVecK {
        let mut t1 = [[0; N]; K];
        for (poly, bytes) in t1
            .iter_mut()
            .zip(self.0[RHO_BYTES..].as_chunks::<T1_POLY_BYTES>().0)
        {
            *poly = unpack_bits(bytes, 10);
        }
        t1
    }
}

impl From<[u8; PUBLIC_KEY_BYTES]> for PublicKeyBytes {
    fn from(bytes: [u8; PUBLIC_KEY_BYTES]) -> Self {
        Self(bytes)
    }
}

impl AsRef<[u8]> for PublicKeyBytes {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// `c_tilde || z || h` with a canonical hint block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SignatureBytes([u8; SIGNATURE_BYTES]);

const Z_OFFSET: usize = C_TILDE_BYTES;
const HINT_OFFSET: usize = Z_OFFSET + L * Z_POLY_BYTES;

impl SignatureBytes {
    /// Accept exactly [`SIGNATURE_BYTES`] bytes whose hint block decodes.
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        let encoded: [u8; SIGNATURE_BYTES] = bytes.try_into().map_err(|_| Error::Length {
            kind: "signature",
            actual: bytes.len(),
            expected: SIGNATURE_BYTES,
        })?;
        decode_hint(&encoded[HINT_OFFSET..])?;
        Ok(Self(encoded))
    }

    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; SIGNATURE_BYTES] {
        &self.0
    }

    #[must_use]
    pub fn c_tilde(&self) -> &[u8; C_TILDE_BYTES] {
        self.0[..C_TILDE_BYTES].try_into().expect("fixed prefix")
    }

    /// FIPS 204 Algorithm 27, `sigDecode`.
    #[must_use]
    pub fn decode(&self) -> DecodedSignature {
        let mut z = [[0; N]; L];
        for (poly, bytes) in z
            .iter_mut()
            .zip(self.0[Z_OFFSET..HINT_OFFSET].as_chunks::<Z_POLY_BYTES>().0)
        {
            // BitUnpack with `a = gamma1 - 1`, `b = gamma1`: `z = gamma1 - raw`,
            // already centered in `(-gamma1, gamma1]`.
            *poly = unpack_bits(bytes, Z_BITS).map(|raw| GAMMA1 - raw);
        }
        DecodedSignature {
            c_tilde: *self.c_tilde(),
            z,
            hint: decode_hint(&self.0[HINT_OFFSET..]).expect("checked at parse"),
        }
    }
}

impl AsRef<[u8]> for SignatureBytes {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// The fields of a signature after `sigDecode`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodedSignature {
    pub c_tilde: [u8; C_TILDE_BYTES],
    /// Centered in `(-gamma1, gamma1]`; the norm bound is checked later.
    pub z: PolyVecL,
    pub hint: [[bool; N]; K],
}

/// `w1Encode(w1)`: `k` polynomials of `W1_BITS`-wide fields, every field
/// below `m = (q - 1)/(2 gamma2)`.
///
/// The range is an invariant of the type. For `m = 16` every nibble is a
/// `w1` value, but for `m = 44` a 6-bit field can hold `44..=63`, which no
/// `w1Encode` output contains. The verifier hashes these bytes into
/// `c_tilde` and reduces `2 gamma2 w1` modulo `q`, so a field of `m + x`
/// would be hashed as one string and proved as the value `x`; [`parse`]
/// refuses it.
///
/// [`parse`]: Self::parse
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct W1Bytes([u8; W1_BYTES]);

impl W1Bytes {
    /// The canonical encoding check: the length, then every field in
    /// `[0, m)`.
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        let bytes: [u8; W1_BYTES] = bytes.try_into().map_err(|_| Error::Length {
            kind: "w1 encoding",
            actual: bytes.len(),
            expected: W1_BYTES,
        })?;
        let in_range = bytes
            .as_chunks::<W1_POLY_BYTES>()
            .0
            .iter()
            .all(|poly| unpack_bits(poly, W1_BITS).iter().all(|&c| c < W1_VALUES));
        if in_range {
            Ok(Self(bytes))
        } else {
            Err(Error::W1Range)
        }
    }

    /// `w1Encode` of the zero vector, the `w1` of a padded record.
    #[must_use]
    pub const fn zero() -> Self {
        Self([0; W1_BYTES])
    }

    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; W1_BYTES] {
        &self.0
    }

    /// FIPS 204 Algorithm 28, `w1Encode`: `SimpleBitPack` with `b = m - 1`.
    /// Panics on a coefficient outside `[0, m)`, which `HighBits` and
    /// `UseHint` never produce.
    #[must_use]
    pub fn encode(w1: &PolyVecK) -> Self {
        let mut out = [0; W1_BYTES];
        for (bytes, poly) in out.as_chunks_mut::<W1_POLY_BYTES>().0.iter_mut().zip(w1) {
            assert!(
                poly.iter().all(|c| (0..W1_VALUES).contains(c)),
                "w1 coefficient outside [0, m)"
            );
            pack_bits(poly, W1_BITS, bytes);
        }
        Self(out)
    }

    /// The fields as ring elements with coefficients in `[0, m)`.
    #[must_use]
    pub fn decode(&self) -> PolyVecK {
        let mut w1 = [[0; N]; K];
        for (poly, bytes) in w1.iter_mut().zip(self.0.as_chunks::<W1_POLY_BYTES>().0) {
            *poly = unpack_bits(bytes, W1_BITS);
        }
        w1
    }

    /// The aggregate wire form: consecutive fields `(a, b)` of each
    /// polynomial as the `W1_PAIR_BITS`-wide integer `a + m b`, packed
    /// little-endian. A bijection between canonical `w1Encode` strings and
    /// the strings [`from_wire`] accepts.
    ///
    /// [`from_wire`]: Self::from_wire
    #[must_use]
    pub fn to_wire(&self) -> [u8; W1_WIRE_BYTES] {
        let mut out = [0; W1_WIRE_BYTES];
        let polys = out.as_chunks_mut::<W1_WIRE_POLY_BYTES>().0;
        for (bytes, poly) in polys.iter_mut().zip(self.decode()) {
            for (index, pair) in poly.as_chunks::<2>().0.iter().enumerate() {
                let value = pair[0] + W1_VALUES * pair[1];
                for t in 0..W1_PAIR_BITS {
                    let bit = W1_PAIR_BITS * index + t;
                    bytes[bit / 8] |= (((value >> t) & 1) as u8) << (bit % 8);
                }
            }
        }
        out
    }

    /// Inverse of [`to_wire`]: the length, then every pair below `m^2`, so
    /// one `w1` has one wire string.
    ///
    /// [`to_wire`]: Self::to_wire
    pub fn from_wire(bytes: &[u8]) -> Result<Self> {
        let bytes: &[u8; W1_WIRE_BYTES] = bytes.try_into().map_err(|_| Error::Length {
            kind: "w1 wire encoding",
            actual: bytes.len(),
            expected: W1_WIRE_BYTES,
        })?;
        let mut w1 = [[0; N]; K];
        for (poly, bytes) in w1.iter_mut().zip(bytes.as_chunks::<W1_WIRE_POLY_BYTES>().0) {
            for (index, pair) in poly.as_chunks_mut::<2>().0.iter_mut().enumerate() {
                let mut value = 0;
                for t in 0..W1_PAIR_BITS {
                    let bit = W1_PAIR_BITS * index + t;
                    value |= i32::from((bytes[bit / 8] >> (bit % 8)) & 1) << t;
                }
                if value >= W1_VALUES * W1_VALUES {
                    return Err(Error::W1Range);
                }
                *pair = [value % W1_VALUES, value / W1_VALUES];
            }
        }
        Ok(Self::encode(&w1))
    }
}

impl AsRef<[u8]> for W1Bytes {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// `SimpleBitPack` (Algorithm 16) of 256 nonnegative coefficients below
/// `2^bits` into little-endian `bits`-wide fields of the zeroed `out`.
fn pack_bits(poly: &Poly, bits: usize, out: &mut [u8]) {
    debug_assert_eq!(out.len() * 8, N * bits);
    for (k, &coefficient) in poly.iter().enumerate() {
        for t in 0..bits {
            let bit = bits * k + t;
            out[bit / 8] |= (((coefficient >> t) & 1) as u8) << (bit % 8);
        }
    }
}

/// `SimpleBitUnpack` (Algorithm 19) of 256 little-endian `bits`-wide fields.
fn unpack_bits(bytes: &[u8], bits: usize) -> Poly {
    debug_assert_eq!(bytes.len() * 8, N * bits);
    let mut poly = [0; N];
    for (k, coefficient) in poly.iter_mut().enumerate() {
        for t in 0..bits {
            let bit = bits * k + t;
            *coefficient |= i32::from((bytes[bit / 8] >> (bit % 8)) & 1) << t;
        }
    }
    poly
}

/// FIPS 204 Algorithm 21, `HintBitUnpack`, refusing every non-canonical
/// encoding: cumulative counts out of order or above `omega`, indices not
/// strictly increasing within a polynomial, nonzero padding.
fn decode_hint(y: &[u8]) -> Result<[[bool; N]; K]> {
    debug_assert_eq!(y.len(), HINT_BYTES);
    let mut hint = [[false; N]; K];
    let mut index = 0;
    for (i, poly) in hint.iter_mut().enumerate() {
        let end = usize::from(y[OMEGA + i]);
        if end < index || end > OMEGA {
            return Err(Error::Hint("cumulative count decreases or exceeds omega"));
        }
        let first = index;
        while index < end {
            if index > first && y[index - 1] >= y[index] {
                return Err(Error::Hint("indices are not strictly increasing"));
            }
            poly[usize::from(y[index])] = true;
            index += 1;
        }
    }
    if y[index..OMEGA].iter().any(|&byte| byte != 0) {
        return Err(Error::Hint("nonzero padding after the last index"));
    }
    Ok(hint)
}

/// FIPS 204 Algorithm 36, `Decompose`:
/// `(r1, r0)` with `r = r1 * 2 gamma2 + r0 mod q`, `r1 in [0, m)` and
/// `r0 in (-gamma2, gamma2]`, except that `r1 = 0, r0 = r0' - 1` when
/// `r - r0' = q - 1`.
#[must_use]
pub fn decompose(r: i32) -> (i32, i32) {
    let r = reduce(i64::from(r));
    let mut r0 = r % (2 * GAMMA2);
    if r0 > GAMMA2 {
        r0 -= 2 * GAMMA2;
    }
    if r - r0 == Q - 1 {
        (0, r0 - 1)
    } else {
        ((r - r0) / (2 * GAMMA2), r0)
    }
}

/// FIPS 204 Algorithm 37, `HighBits`.
#[must_use]
pub fn high_bits(r: i32) -> i32 {
    decompose(r).0
}

/// FIPS 204 Algorithm 40, `UseHint`, with `m = (q - 1)/(2 gamma2)`.
#[must_use]
pub fn use_hint(hint: bool, r: i32) -> i32 {
    let (r1, r0) = decompose(r);
    if !hint {
        r1
    } else if r0 > 0 {
        (r1 + 1) % W1_VALUES
    } else {
        (r1 + W1_VALUES - 1) % W1_VALUES
    }
}

#[cfg(test)]
mod tests {
    use super::super::hash::shake256;
    use super::*;
    use sha3_legacy::digest::XofReader;

    fn stream(label: &[u8]) -> impl FnMut() -> i32 {
        let mut reader = shake256(&[b"aerie-mldsa-native/codec-test", label]);
        move || {
            let mut bytes = [0_u8; 4];
            reader.read(&mut bytes);
            reduce(i64::from(u32::from_le_bytes(bytes)))
        }
    }

    /// FIPS 204 Algorithm 39, `MakeHint`, the signer side of the hint lemma.
    fn make_hint(z: i32, r: i32) -> bool {
        high_bits(r) != high_bits(reduce(i64::from(r) + i64::from(z)))
    }

    #[test]
    fn decompose_splits_every_residue() {
        let mut next = stream(b"decompose");
        let edge = [0, 1, GAMMA2, 2 * GAMMA2, Q - 1, Q - 2, Q - GAMMA2];
        for r in edge.into_iter().chain((0..10_000).map(|_| next())) {
            let (r1, r0) = decompose(r);
            assert!((0..W1_VALUES).contains(&r1), "r1 = {r1} for r = {r}");
            assert!(r0.abs() <= GAMMA2, "r0 = {r0} for r = {r}");
            assert_eq!(
                reduce(i64::from(r1) * 2 * i64::from(GAMMA2) + i64::from(r0)),
                r
            );
        }
    }

    /// `UseHint(MakeHint(z, r), r) = HighBits(r + z)` for `|z| <= gamma2`
    /// (FIPS 204 Section 7.4), the property the verifier relies on.
    #[test]
    fn use_hint_recovers_high_bits() {
        let mut next = stream(b"hint");
        for _ in 0..20_000 {
            let r = next();
            let z = next() % (GAMMA2 + 1) - GAMMA2 / 2;
            let expected = high_bits(reduce(i64::from(r) + i64::from(z)));
            assert_eq!(use_hint(make_hint(z, r), r), expected, "r = {r}, z = {z}");
        }
    }

    #[test]
    fn w1_encoding_round_trips() {
        let mut next = stream(b"w1");
        let w1: PolyVecK = core::array::from_fn(|_| core::array::from_fn(|_| next() % W1_VALUES));
        let bytes = W1Bytes::encode(&w1);
        assert_eq!(bytes.decode(), w1);
        assert_eq!(W1Bytes::parse(bytes.as_bytes()).unwrap(), bytes);
        assert!(matches!(
            W1Bytes::parse(&bytes.as_bytes()[1..]),
            Err(Error::Length { actual, .. }) if actual == W1_BYTES - 1
        ));
        let wire = bytes.to_wire();
        assert_eq!(W1Bytes::from_wire(&wire).unwrap(), bytes);
        assert!(matches!(
            W1Bytes::from_wire(&wire[1..]),
            Err(Error::Length { actual, .. }) if actual == W1_WIRE_BYTES - 1
        ));
    }

    /// Every field of `m - 1` parses and is the largest that does: a field
    /// of `m` exists only when `m` is not a power of two, and is refused.
    #[test]
    fn w1_fields_at_or_above_m_are_refused() {
        let top: PolyVecK = [[W1_VALUES - 1; N]; K];
        let bytes = W1Bytes::encode(&top);
        assert_eq!(W1Bytes::parse(bytes.as_bytes()).unwrap().decode(), top);
        assert_eq!(W1Bytes::zero().decode(), [[0; N]; K]);

        if W1_VALUES < 1 << W1_BITS {
            for cell in [0, 1, N - 1] {
                let mut poly = [0; N];
                poly[cell] = W1_VALUES;
                let mut raw = [0; W1_BYTES];
                pack_bits(&poly, W1_BITS, &mut raw[W1_BYTES - W1_POLY_BYTES..]);
                assert_eq!(W1Bytes::parse(&raw), Err(Error::W1Range), "cell {cell}");
            }
            assert_eq!(W1Bytes::parse(&[0xff; W1_BYTES]), Err(Error::W1Range));
            assert_eq!(
                W1Bytes::from_wire(&[0xff; W1_WIRE_BYTES]),
                Err(Error::W1Range)
            );
            // The last pair of the last polynomial: `m^2 - 1` is the
            // pair `(m - 1, m - 1)`, `m^2` has no preimage.
            let last = W1_WIRE_BYTES * 8 - W1_PAIR_BITS;
            let with_pair = |value: i32| {
                let mut wire = [0u8; W1_WIRE_BYTES];
                for t in 0..W1_PAIR_BITS {
                    wire[(last + t) / 8] |= (((value >> t) & 1) as u8) << ((last + t) % 8);
                }
                W1Bytes::from_wire(&wire)
            };
            let top_pair = with_pair(W1_VALUES * W1_VALUES - 1).unwrap().decode();
            assert_eq!(top_pair[K - 1][N - 2..], [W1_VALUES - 1; 2]);
            assert_eq!(with_pair(W1_VALUES * W1_VALUES), Err(Error::W1Range));
        } else {
            assert!(W1Bytes::parse(&[0xff; W1_BYTES]).is_ok());
            // With `m = 16` a pair is the byte `w1Encode` writes.
            assert_eq!(bytes.to_wire().as_slice(), bytes.as_bytes().as_slice());
            assert!(W1Bytes::from_wire(&[0xff; W1_WIRE_BYTES]).is_ok());
        }
    }

    fn signature_with_hint(hint: &[u8; HINT_BYTES]) -> [u8; SIGNATURE_BYTES] {
        let mut bytes = [0; SIGNATURE_BYTES];
        bytes[HINT_OFFSET..].copy_from_slice(hint);
        bytes
    }

    #[test]
    fn hint_block_is_checked_at_parse() {
        let mut hint = [0_u8; HINT_BYTES];
        assert!(SignatureBytes::parse(&signature_with_hint(&hint)).is_ok());

        // Two indices in the first polynomial, one in the third.
        hint[0] = 3;
        hint[1] = 200;
        hint[2] = 7;
        hint[OMEGA] = 2;
        hint[OMEGA + 1] = 2;
        for count in &mut hint[OMEGA + 2..] {
            *count = 3;
        }
        let decoded = SignatureBytes::parse(&signature_with_hint(&hint))
            .unwrap()
            .decode();
        assert!(decoded.hint[0][3] && decoded.hint[0][200] && decoded.hint[2][7]);
        assert_eq!(decoded.hint.iter().flatten().filter(|&&b| b).count(), 3);

        let mut decreasing = hint;
        decreasing[OMEGA + 3] = 1;
        assert!(matches!(
            SignatureBytes::parse(&signature_with_hint(&decreasing)),
            Err(Error::Hint(_))
        ));
        let mut above_omega = hint;
        above_omega[HINT_BYTES - 1] = OMEGA as u8 + 1;
        assert!(matches!(
            SignatureBytes::parse(&signature_with_hint(&above_omega)),
            Err(Error::Hint(_))
        ));
        let mut unsorted = hint;
        unsorted.swap(0, 1);
        assert!(matches!(
            SignatureBytes::parse(&signature_with_hint(&unsorted)),
            Err(Error::Hint(_))
        ));
        let mut padded = hint;
        padded[3] = 1;
        assert!(matches!(
            SignatureBytes::parse(&signature_with_hint(&padded)),
            Err(Error::Hint(_))
        ));
        assert!(matches!(
            SignatureBytes::parse(&[0; SIGNATURE_BYTES - 1]),
            Err(Error::Length { .. })
        ));
    }

    #[test]
    fn z_unpacks_centered() {
        // A field of zero decodes to `gamma1`; all ones to `gamma1 - 2^bits + 1`.
        let mut bytes = [0; SIGNATURE_BYTES];
        for bit in 0..Z_BITS {
            bytes[Z_OFFSET + bit / 8] |= 1 << (bit % 8);
        }
        let decoded = SignatureBytes::parse(&bytes).unwrap().decode();
        assert_eq!(decoded.z[0][0], GAMMA1 - ((1 << Z_BITS) - 1));
        assert_eq!(decoded.z[0][1], GAMMA1);
        assert_eq!(decoded.z[L - 1][255], GAMMA1);
    }

    #[test]
    fn t1_unpacks_ten_bit_fields() {
        let mut bytes = [0; PUBLIC_KEY_BYTES];
        // Coefficient 0 = 0x3ff, coefficient 1 = 0x001 in the first polynomial.
        bytes[RHO_BYTES] = 0xff;
        bytes[RHO_BYTES + 1] = 0x07;
        let t1 = PublicKeyBytes::from(bytes).t1();
        assert_eq!(t1[0][0], 0x3ff);
        assert_eq!(t1[0][1], 1);
        assert_eq!(t1[K - 1][255], 0);
        assert!(matches!(
            PublicKeyBytes::parse(&bytes[1..]),
            Err(Error::Length { .. })
        ));
    }
}
