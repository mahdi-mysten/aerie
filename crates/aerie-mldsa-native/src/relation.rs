//! The public targets and the exact witness of `specs/mldsa.md` Sections 2
//! and 3.
//!
//! For a record `(pk, m)` with revealed `w1` the verifier derives `A`
//! (centered, coefficient domain) and `T = c t1 2^d + 2 gamma2 w1 mod q`
//! (centered). The prover, who holds the signature, runs FIPS 204
//! Algorithm 3 in full and then rewrites its acceptance as integers: the
//! class `s` of every coefficient, the distances `a`, `b` of `u` to the
//! ends of its interval `U(s)`, the quotient `v` of `A z - u - T` by `q`,
//! and the unused hint budget `sigma`. Section 4 proves exactly the windows
//! and links on these values, and [`check_witness`] is that proof's Boolean
//! level over the integers.

use super::{
    codec::{use_hint, DecodedSignature, PublicKeyBytes, SignatureBytes, W1Bytes},
    digits::Family,
    error::{Error, Result},
    hash::{challenge_hash, message_representative, public_key_hash, sample_in_ball},
    hint::Indicators,
    params::{
        C_TILDE_BYTES, D, GAMMA2, K, L, N, OMEGA_I32, Q, TR_BYTES, TWO_GAMMA2, Z_INFINITY_BOUND,
    },
    ring::{
        center, center_poly, expand_a, intt, negacyclic_mul_acc, ntt, pointwise, reduce, residues,
        Matrix, Poly, PolyVecK, PolyVecL,
    },
};

const Q64: i64 = Q as i64;

/// What the verifier keeps from a public key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodedPublicKey {
    /// The encoded key, so a cached key feeds the instance digest and the
    /// record's `pk` framing without the raw record at hand.
    pub bytes: PublicKeyBytes,
    /// `NTT^-1(ExpandA(rho))`, `k x l`, centered in `[-(q-1)/2, (q-1)/2]`.
    pub a: Matrix,
    /// `t1 * 2^d`, in `[0, q)`; the scaling never reaches `q`.
    pub t1_2d: PolyVecK,
    /// `tr = SHAKE256(pk, 64)`, so `mu` needs only the message.
    pub tr: [u8; TR_BYTES],
}

impl DecodedPublicKey {
    /// `mu` for a message under the empty context.
    #[must_use]
    pub fn message_representative(&self, message: &[u8]) -> [u8; TR_BYTES] {
        message_representative(&self.tr, message)
    }
}

/// Section 2 steps 1 and 4: `A` in the coefficient domain and `t1 2^d`.
#[must_use]
pub fn decode_public(public_key: &PublicKeyBytes) -> DecodedPublicKey {
    let a = expand_a(public_key.rho()).map(|row| row.map(|entry| center_poly(&intt(&entry))));
    DecodedPublicKey {
        bytes: public_key.clone(),
        a,
        t1_2d: scale_t1(&public_key.t1()),
        tr: public_key_hash(public_key.as_bytes()),
    }
}

fn scale_t1(t1: &PolyVecK) -> PolyVecK {
    t1.map(|poly| poly.map(|coefficient| coefficient << D))
}

/// Section 2 steps 2 and 3 for one record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifierTargets {
    /// `c t1 2^d + 2 gamma2 w1 mod q`, centered.
    pub t: PolyVecK,
    pub mu: [u8; TR_BYTES],
    pub c_tilde: [u8; C_TILDE_BYTES],
    /// `SampleInBall(c_tilde)`, coefficients in `{-1, 0, 1}`.
    pub c: Poly,
}

/// The verifier's per-record derivation from the public key, the message
/// and the revealed `w1` bytes.
#[must_use]
pub fn verifier_targets(
    public_key: &PublicKeyBytes,
    message: &[u8],
    w1_bytes: &W1Bytes,
) -> VerifierTargets {
    let mu = message_representative(&public_key_hash(public_key.as_bytes()), message);
    verifier_targets_from_parts(&scale_t1(&public_key.t1()), &mu, w1_bytes)
}

/// [`verifier_targets`] when `t1 2^d` and `mu` are already at hand, as they
/// are after [`decode_public`].
#[must_use]
pub fn verifier_targets_from_parts(
    t1_2d: &PolyVecK,
    mu: &[u8; TR_BYTES],
    w1_bytes: &W1Bytes,
) -> VerifierTargets {
    let c_tilde = challenge_hash(mu, w1_bytes.as_bytes());
    let c = sample_in_ball(&c_tilde);
    let ct1 = challenge_times_t1(&c, t1_2d);
    let w1 = w1_bytes.decode();
    let mut t = [[0; N]; K];
    for ((t, ct1), w1) in t.iter_mut().zip(&ct1).zip(&w1) {
        for ((t, &ct1), &w1) in t.iter_mut().zip(ct1).zip(w1) {
            *t = center(reduce(i64::from(ct1) + i64::from(TWO_GAMMA2 * w1)));
        }
    }
    VerifierTargets {
        t,
        mu: *mu,
        c_tilde,
        c,
    }
}

/// `NTT^-1(NTT(c) o NTT(t1 2^d))`, residues in `[0, q)`.
fn challenge_times_t1(c: &Poly, t1_2d: &PolyVecK) -> PolyVecK {
    let c_hat = ntt(&residues(c));
    t1_2d.map(|t1| intt(&pointwise(&c_hat, &ntt(&t1))))
}

/// `A z` over the integers, `k` rows of `i64`.
fn integer_product(a: &Matrix, z: &[Poly]) -> [[i64; N]; K] {
    let mut product = [[0; N]; K];
    for (row, a_row) in product.iter_mut().zip(a) {
        for (a_entry, z_m) in a_row.iter().zip(z) {
            negacyclic_mul_acc(row, a_entry, z_m);
        }
    }
    product
}

/// The exact witness of one record: FIPS 204 acceptance of `(c_tilde, z,
/// h)` rewritten as integers in the windows of Section 3.
///
/// Flattened in canonical order: ring element `m` of `z` is
/// `z[m * 256..(m + 1) * 256]`, likewise `a`, `b`, `s`, `v` with `kappa`.
/// Per coefficient, with `u = center_q(w' - 2 gamma2 w1)` and `s` the class
/// of `(w1, u)` by (2.2): `a = u - L(s)` and `b = H(s) - u` are both
/// nonnegative, the hint bit is `s^2`, and `A z - u - T = q v`. The record's
/// `sigma = omega - sum s^2` is the unused hint budget. `zbar = -z` is not
/// stored; the digit layout derives it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub z: [i32; L * N],
    pub a: [i32; K * N],
    pub b: [i32; K * N],
    pub s: [i8; K * N],
    pub v: [i32; K * N],
    /// In `[0, omega]` for a derived witness; the `Sigma` window is `[0, 255]`.
    pub sigma: i32,
    /// The signer's `w1`, which the proof reveals and `T` depends on.
    pub w1_bytes: W1Bytes,
}

impl Witness {
    /// The witness of every padded record: the all-zero signature on
    /// `w1 = 0` under `A = 0`, `T = 0`. With `e = e15 = 0`, `L(0) = -gamma2`
    /// and `D(0) = 2 gamma2`, so `a = b = gamma2` puts `u = 0` in `U(0)`,
    /// and `sigma = omega` spends no hint budget. Every identity of Section
    /// 4 holds on it with the same public tables as on a live record, which
    /// is why the PIOP needs no live-row selector.
    #[must_use]
    pub fn padded() -> Self {
        Self {
            z: [0; L * N],
            a: [GAMMA2; K * N],
            b: [GAMMA2; K * N],
            s: [0; K * N],
            v: [0; K * N],
            sigma: OMEGA_I32,
            w1_bytes: W1Bytes::zero(),
        }
    }

    /// `sum s^2`, the weight of the hint `h = s^2`.
    #[must_use]
    pub fn hint_weight(&self) -> usize {
        self.s.iter().filter(|&&s| s != 0).count()
    }

    /// The 256 values that ring element `poly` of `family` holds for this
    /// record under the affine decoding (3.1): `Zbar` is `-z`, `S` is `s`
    /// widened, and `Sigma` (one element) is `sigma` at coefficient 0 and
    /// the offset `136` elsewhere, whose digits are all zero.
    #[must_use]
    pub fn values(&self, family: Family, poly: usize) -> [i32; N] {
        assert!(
            poly < family.polys(),
            "{family} has {} elements",
            family.polys()
        );
        let element = |table: &[i32]| -> [i32; N] {
            table[poly * N..(poly + 1) * N]
                .try_into()
                .expect("ring element")
        };
        match family {
            Family::Z => element(&self.z),
            Family::Zbar => element(&self.z).map(|z| -z),
            Family::A => element(&self.a),
            Family::B => element(&self.b),
            Family::S => core::array::from_fn(|j| i32::from(self.s[poly * N + j])),
            Family::V => element(&self.v),
            Family::Sigma => {
                let mut values = [Family::Sigma.offset(); N];
                values[0] = self.sigma;
                values
            }
        }
    }
}

/// Derive the exact witness of a signature, refusing anything FIPS 204
/// Algorithm 3 refuses and anything whose derived values leave the windows
/// of Section 3.
pub fn exact_witness(
    public_key: &PublicKeyBytes,
    message: &[u8],
    signature: &SignatureBytes,
) -> Result<Witness> {
    let decoded = decode_public(public_key);
    let mu = decoded.message_representative(message);
    exact_witness_from_decoded(&decoded, &mu, signature)
}

/// [`exact_witness`] for a public key that is already decoded.
pub fn exact_witness_from_decoded(
    public_key: &DecodedPublicKey,
    mu: &[u8; TR_BYTES],
    signature: &SignatureBytes,
) -> Result<Witness> {
    let DecodedSignature { c_tilde, z, hint } = signature.decode();
    if z.iter().flatten().any(|&c| c.abs() >= Z_INFINITY_BOUND) {
        return Err(Error::ZBound);
    }
    let c = sample_in_ball(&c_tilde);
    let az = integer_product(&public_key.a, &z);
    let ct1 = challenge_times_t1(&c, &public_key.t1_2d);

    // `w'_approx = A z - c t1 2^d mod q`, then the signer's `w1` through the hint.
    let mut w_approx = [[0; N]; K];
    let mut w1 = [[0; N]; K];
    for kappa in 0..K {
        for j in 0..N {
            let w = reduce(az[kappa][j] - i64::from(ct1[kappa][j]));
            w_approx[kappa][j] = w;
            w1[kappa][j] = use_hint(hint[kappa][j], w);
        }
    }
    let w1_bytes = W1Bytes::encode(&w1);
    if challenge_hash(mu, w1_bytes.as_bytes()) != c_tilde {
        return Err(Error::Challenge);
    }

    // Algorithm 3 has accepted. The class of each coefficient must agree
    // with the hint bit the signature actually carried: (2.2) describes the
    // `u` that `UseHint(h, w')` maps to `w1`, and `w1` was computed with
    // that `h`, so a disagreement is a bug in the table, not a valid record.
    let mut witness = Witness {
        z: flatten_l(&z),
        a: [0; K * N],
        b: [0; K * N],
        s: [0; K * N],
        v: [0; K * N],
        sigma: 0,
        w1_bytes,
    };
    let mut weight = 0;
    for kappa in 0..K {
        for j in 0..N {
            let shift = TWO_GAMMA2 * w1[kappa][j];
            let u = center(reduce(i64::from(w_approx[kappa][j] - shift)));
            let indicators = Indicators::of(w1[kappa][j]);
            let s = indicators.class(u).ok_or(Error::HintClass)?;
            if (s != 0) != hint[kappa][j] {
                return Err(Error::HintBit);
            }
            weight += i32::from(s != 0);
            let a = u - indicators.lower(i32::from(s));
            let b = indicators.upper(i32::from(s)) - u;
            let t = center(reduce(i64::from(ct1[kappa][j]) + i64::from(shift)));
            let numerator = az[kappa][j] - i64::from(u) - i64::from(t);
            if numerator % Q64 != 0 {
                return Err(Error::Relation);
            }
            let v = numerator / Q64;
            check_window(Family::A, i64::from(a))?;
            check_window(Family::B, i64::from(b))?;
            check_window(Family::V, v)?;
            let index = kappa * N + j;
            witness.a[index] = a;
            witness.b[index] = b;
            witness.s[index] = s;
            witness.v[index] = i32::try_from(v).expect("inside the V window");
        }
    }
    if weight > OMEGA_I32 {
        return Err(Error::HintWeight);
    }
    witness.sigma = OMEGA_I32 - weight;
    Ok(witness)
}

fn flatten_l(polys: &PolyVecL) -> [i32; L * N] {
    let mut flat = [0; L * N];
    for (chunk, poly) in flat.as_chunks_mut::<N>().0.iter_mut().zip(polys) {
        chunk.copy_from_slice(poly);
    }
    flat
}

fn check_window(family: Family, value: i64) -> Result<()> {
    if family.contains(value) {
        Ok(())
    } else {
        Err(Error::Window { family, value })
    }
}

/// The Boolean level of Section 4 over the integers, for a witness against
/// the public `A`, `T` and `w1` the proof will be held to: every family in
/// its window, `s in {-1, 0, 1}`, `a + b = D(s)` (4.3), `z + zbar = 0`
/// (4.2, through the `Zbar` window on `-z`), `weight + sigma = omega`
/// (4.4), and `A z - (a + L(s)) - T = q v` coefficientwise (4.1), with `A z`
/// recomputed over the integers.
///
/// A witness that passes here against the targets derived from `w1_bytes`
/// is accepted by the PIOP; one that fails could only yield a rejected proof.
pub fn check_witness(
    public_key: &DecodedPublicKey,
    t: &PolyVecK,
    w1_bytes: &W1Bytes,
    witness: &Witness,
) -> Result<()> {
    for &z in &witness.z {
        check_window(Family::Z, i64::from(z))?;
        check_window(Family::Zbar, -i64::from(z))?;
    }
    let w1 = w1_bytes.decode();
    let mut u = [0; K * N];
    let mut weight = 0;
    for (kappa, w1) in w1.iter().enumerate() {
        for (j, &w1) in w1.iter().enumerate() {
            let index = kappa * N + j;
            let s = i32::from(witness.s[index]);
            check_window(Family::S, i64::from(s))?;
            if s.abs() > 1 {
                return Err(Error::HintClass);
            }
            let (a, b) = (witness.a[index], witness.b[index]);
            check_window(Family::A, i64::from(a))?;
            check_window(Family::B, i64::from(b))?;
            check_window(Family::V, i64::from(witness.v[index]))?;
            let indicators = Indicators::of(w1);
            if a + b != indicators.length(s) {
                return Err(Error::IntervalLink);
            }
            weight += i32::from(s != 0);
            u[index] = a + indicators.lower(s);
        }
    }
    check_window(Family::Sigma, i64::from(witness.sigma))?;
    if weight + witness.sigma != OMEGA_I32 {
        return Err(Error::HintWeight);
    }

    let z: PolyVecL = core::array::from_fn(|m| {
        witness.z[m * N..(m + 1) * N]
            .try_into()
            .expect("ring element")
    });
    let az = integer_product(&public_key.a, &z);
    for kappa in 0..K {
        for j in 0..N {
            let index = kappa * N + j;
            let residual = az[kappa][j]
                - i64::from(u[index])
                - i64::from(t[kappa][j])
                - Q64 * i64::from(witness.v[index]);
            if residual != 0 {
                return Err(Error::Relation);
            }
        }
    }
    Ok(())
}

/// The public key of the padded records, `A = 0`, which no `rho` expands
/// to; built row by row to keep the test helper's stack frame small.
#[cfg(test)]
pub(crate) fn zero_public_key() -> DecodedPublicKey {
    DecodedPublicKey {
        bytes: PublicKeyBytes::from([0; super::params::PUBLIC_KEY_BYTES]),
        a: core::array::from_fn(|_| [[0; N]; L]),
        t1_2d: [[0; N]; K],
        tr: [0; TR_BYTES],
    }
}

#[cfg(test)]
mod tests {
    use super::super::params::Z_B;
    use super::*;

    fn check_padded(witness: &Witness) -> Result<()> {
        check_witness(&zero_public_key(), &[[0; N]; K], &W1Bytes::zero(), witness)
    }

    /// Each identity of Section 4 catches the edit that breaks only it.
    #[test]
    fn check_witness_catches_each_broken_identity() {
        check_padded(&Witness::padded()).unwrap();

        let mut moved_class = Witness::padded();
        moved_class.s[3] = 1;
        assert_eq!(check_padded(&moved_class), Err(Error::IntervalLink));
        moved_class.s[3] = -1;
        assert_eq!(check_padded(&moved_class), Err(Error::IntervalLink));

        let mut out_of_classes = Witness::padded();
        out_of_classes.s[3] = 2;
        assert_eq!(check_padded(&out_of_classes), Err(Error::HintClass));
        out_of_classes.s[3] = -8;
        assert_eq!(check_padded(&out_of_classes), Err(Error::HintClass));

        // A consistent move of `u` to the top of `U(0)` with the quotient
        // left behind breaks only the ring relation.
        let mut shifted = Witness::padded();
        shifted.a[0] = 2 * GAMMA2;
        shifted.b[0] = 0;
        assert_eq!(check_padded(&shifted), Err(Error::Relation));

        let mut excess_slack = Witness::padded();
        excess_slack.sigma = OMEGA_I32 + 1;
        assert_eq!(check_padded(&excess_slack), Err(Error::HintWeight));
        excess_slack.sigma = 256;
        assert!(matches!(
            check_padded(&excess_slack),
            Err(Error::Window {
                family: Family::Sigma,
                ..
            })
        ));

        let mut large_z = Witness::padded();
        large_z.z[17] = Z_B + 1;
        assert_eq!(
            check_padded(&large_z),
            Err(Error::Window {
                family: Family::Zbar,
                value: -i64::from(Z_B) - 1
            })
        );
        large_z.z[17] = -Z_B - 1;
        assert_eq!(
            check_padded(&large_z),
            Err(Error::Window {
                family: Family::Z,
                value: -i64::from(Z_B) - 1
            })
        );

        let mut negative_b = Witness::padded();
        negative_b.a[5] = 2 * GAMMA2 + 1;
        negative_b.b[5] = -1;
        assert!(matches!(
            check_padded(&negative_b),
            Err(Error::Window {
                family: Family::B,
                value: -1
            })
        ));
    }

    /// Section 2, integer lift: with every committed value at the far end
    /// of its window, `s` anywhere in the digit alphabet and `|A|`, `|T|` at
    /// `(q - 1)/2`, the doubled identities (4.1) and (4.3), with the halves
    /// of (2.3) cleared, and the identities (4.2) and (4.4) all stay below
    /// `p / 2` for the opening field's `p = 2^64 - 59`. A field identity on
    /// in-window values is therefore an integer identity.
    #[test]
    fn identities_lift_to_the_integers_over_the_whole_windows() {
        let half_p = ((1_i128 << 64) - 59) / 2;
        let q = i128::from(Q);
        let gamma2 = i128::from(GAMMA2);
        let reach = |family: Family| {
            i128::from(family.lower())
                .abs()
                .max(i128::from(family.upper()).abs())
        };
        let s = reach(Family::S);
        let az = i128::try_from(L * N).expect("fits") * ((q - 1) / 2) * reach(Family::Z);
        assert!(az < 1_i128 << 53);
        // The widest quotient window, eight digits, keeps `q v` below `2^54`.
        assert!(q * reach(Family::V) < 1_i128 << 54);
        let ring = 2 * az
            + 2 * reach(Family::A)
            + 2 * (gamma2 + 1)
            + (3 * gamma2 + 1) * s
            + (gamma2 + 1) * s * s
            + 2 * ((q - 1) / 2)
            + 2 * q * reach(Family::V);
        assert!(ring < half_p, "(4.1) doubled reaches {ring}");
        let ab = 2 * (reach(Family::A) + reach(Family::B))
            + 2 * 2 * gamma2
            + s
            + (2 * gamma2 + 2) * s * s;
        assert!(ab < half_p, "(4.3) doubled reaches {ab}");
        assert!(reach(Family::Z) + reach(Family::Zbar) < half_p);
        let hint = i128::try_from(K * N).expect("fits") * s * s + 16 * 8 + 8 + 136;
        assert!(hint < half_p);
    }

    #[test]
    fn padded_values_follow_the_family_table() {
        let padded = Witness::padded();
        assert_eq!(padded.values(Family::Z, L - 1), [0; N]);
        assert_eq!(padded.values(Family::Zbar, 0), [0; N]);
        assert_eq!(padded.values(Family::A, K - 1), [GAMMA2; N]);
        assert_eq!(padded.values(Family::B, 0), [GAMMA2; N]);
        assert_eq!(padded.values(Family::S, 2), [0; N]);
        assert_eq!(padded.values(Family::V, 1), [0; N]);
        let sigma = padded.values(Family::Sigma, 0);
        assert_eq!(sigma[0], OMEGA_I32);
        assert!(sigma[1..].iter().all(|&x| x == 136));
    }
}
