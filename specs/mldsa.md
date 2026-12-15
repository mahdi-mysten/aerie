# Aerie ML-DSA aggregation: ML-DSA-44 and ML-DSA-65 (experimental, wire v1)

| Field | Value |
| --- | --- |
| Status | experimental; wire v1 is not frozen and has had no external review; soundness accounting and open obligations in [`mldsa-ledger.md`](mldsa-ledger.md); no projection |
| Applies to | homogeneous ML-DSA-44 or ML-DSA-65 (FIPS 204, categories 2 and 3) aggregates, one parameter set per aggregate, empty context string, at most 256 records |
| Statement | exact FIPS 204 Algorithm 3 acceptance for every record (bounds, hint weight and hint semantics included), with the challenge recomputed natively from the revealed `w1` |
| Reuses | Akita one-group commitments and openings, the width-4 digit kernels of the Falcon prover (basis-16 product, range leaf, source link), the three-stage ordinary sumcheck framing, the Falcon negacyclic public functional |
| Last reviewed | 2026-12-15 |

## 1. What differs from Falcon, and why

ML-DSA verification (FIPS 204 Algorithm 3) recomputes the challenge from a hash of
the signer's own `w1`, which depends on the witness `z`. Aerie proves no hashing, so
each record MUST reveal its `w1` in the proof (704 bytes for ML-DSA-44, 768 for
ML-DSA-65, Section 6), and the verifier
recomputes `c` itself exactly as Falcon's verifier recomputes `HashToPoint`. The
proof then shows the lattice part of verification for every record.

ML-DSA's bounds are per coefficient (infinity norm), so Falcon's norm projection,
four-square slack and encoding budget do not apply. Every bounded quantity is
committed as balanced base-16 digits and range-checked with the existing digit
predicates. A digit window is an interval of `16^t` integers; the FIPS 204 bounds
are not of that form (for ML-DSA-65, `gamma1 - beta - 1 = 524,091` and `gamma2 = 261,888`), so each
exact interval is proved by two one-sided digit windows tied by a linear link, the
textbook `x - lo >= 0`, `hi - x >= 0` form. The modulus-`q` reduction is discharged
by a committed, range-checked integer quotient instead of Falcon's residual
projection: the ML-DSA residual is about `2^47`, far too large for the clear
projection to stay below `p/2`.

Everything committed lives on one Boolean domain, so one Akita group at one opening
point carries every polynomial, and no instance is inactive in any round.

## 2. Parameters, inputs and statement

Both sets share `q = 8,380,417`, `n = 256`, `d = 13`. The rest is the row of FIPS 204
Table 1, with the constants derived from it:

| | ML-DSA-44 | ML-DSA-65 |
| --- | ---: | ---: |
| `(k, l)` | (4, 4) | (6, 5) |
| `tau`, `eta`, `beta = tau * eta` | 39, 2, 78 | 49, 4, 196 |
| `gamma1` | `2^17` | `2^19` |
| `gamma2` | `(q - 1)/88 = 95,232` | `(q - 1)/32 = 261,888` |
| `m = (q - 1)/(2 gamma2)`, the number of `w1` values | 44 | 16 |
| `omega` | 80 | 55 |
| `c_tilde` bytes | 32 | 48 |
| public key bytes (`rho \|\| t1`) | 1,312 | 1,952 |
| signature bytes (`c_tilde \|\| z \|\| h`) | 2,420 | 3,309 |
| `w1Encode(w1)` bytes | 768 (6 bits x 1,024) | 768 (4 bits x 1,536) |
| `w1` bytes on the aggregate wire | 704 (11 bits x 512 pairs) | 768 |
| `2 gamma2` | 190,464 | 523,776 |
| `Z_B = gamma1 - beta - 1` | 130,993 | 524,091 |
| parameter-set byte | 44 | 65 |

An aggregate holds records of one parameter set. The two sets are two instantiations
of the same protocol and differ only in the constants above, the number of committed
tables (Section 3) and the number of stage-three instances (Section 4). `KB` means
1,000 bytes in reports.

Inputs. The aggregator (prover) receives exactly the FIPS 204 outputs of each
signer: `(pk_i, m_i, sigma_i)`. It is not the signer and holds no seed, no `y`, no
`s1`, `s2`, `t0` and no signing randomness. The verifier receives `(pk_i, m_i)` for
every record and the proof. The context string is the empty string for every record
(FIPS 204 `ctx = ""`); the pre-hash variant is out of scope.

Signer sets. A set of public keys that signs repeatedly (a validator set) MAY be
decoded once into a `SignerSet`: for each key, `A_i = NTT^-1(ExpandA(rho_i))` centered,
`t1_i 2^d`, `tr_i = SHAKE256(pk_i, 64)` and the key bytes. A record then names its key
by index into the set. Both roles accept records with raw keys or with set keys; the
proof bytes and the transcript are identical either way, since the set only caches
what step 1 below derives.

A record is `(pk_i, m_i)`. The proof carries `w1_i` (packed, Section 6) for each live record
in record order. For each record the verifier derives, natively:

1. `(rho_i, t1_i) = pkDecode(pk_i)`, `A_hat_i = ExpandA(rho_i)` (SHAKE128),
   `tr_i = SHAKE256(pk_i, 64)`, `mu_i = SHAKE256(tr_i || 0x00 || 0x00 || m_i, 64)`
   (empty context, as the signer uses). With a `SignerSet`, only `mu_i` is computed.
2. Every field of `w1_i` MUST be in `[0, m - 1]`, and the verifier MUST reject the
   proof otherwise. For `m = 16` every 4-bit field qualifies. For `m = 44` a 6-bit
   field can hold `44..63`, which is no `w1Encode` output: the bytes would be hashed
   as written while `T` reduces `2 gamma2 w1` modulo `q`, so the proof would hold for
   a `w1` other than the one hashed. Then
   `c_tilde_i = SHAKE256(mu_i || w1_i, lambda/4)` (32 or 48 bytes) and
   `c_i = SampleInBall(c_tilde_i)`.
3. `T_i = NTT^-1(NTT(c_i) o NTT(t1_i * 2^d)) + 2 gamma2 * w1_i mod q`, a vector of
   `k` ring elements, stored centered in `(-q/2, q/2]`.
4. `A_i = NTT^-1(A_hat_i)` as `k x l` ring elements, stored centered.
5. The per-coefficient class indicators `e_i(j) = [w1_i(j) != 0]` and
   `e_top_i(j) = [w1_i(j) = m - 1]` for the `k n` coefficients of `w1_i`.

**Exact statement.** For every live record there exist `z_i in Z[X]/(X^n+1)^l` and a
hint vector `h_i in {0,1}^{k n}` such that FIPS 204 Algorithm 3 accepts
`(c_tilde_i, z_i, h_i)` as a signature on `m_i` under `pk_i` with `c_tilde_i =
SHAKE256(mu_i || w1_i, lambda/4)`. Spelled out, with `w'_i = A_i z_i - c_i t1_i 2^d mod q`:

```
|z_i|_inf <= Z_B,   weight(h_i) <= omega,   UseHint(h_i, w'_i) = w1_i.          (2.1)
```

The verifier accepts exactly the `(pk_i, m_i, w1_i)` for which such `(z_i, h_i)`
exist. Hint weight above `omega` has no canonical encoding, so (2.1) is the whole of
FIPS 204 verification. Zero knowledge is not claimed.

The statement is existence. The proof does not bind the signature bytes the
aggregator was given: it shows that some signature on `m_i` verifies under `pk_i`,
and the verifier never sees `(z_i, h_i)`. Under EUF-CMA that is what a verifier of
the individual signatures learns, namely that the holder of `pk_i` signed `m_i`. A
caller that needs one particular signature string (strong unforgeability, or a
signature used as an identifier) MUST NOT rely on the aggregate for it. The proof
also says nothing about distinct records: a deployment that counts signers MUST
reject repeated keys itself.

**Coefficient form.** Write `u = center_q(w' - 2 gamma2 w1)` per coefficient. For one
coefficient with public `w1 in [0, m - 1]`, `e = [w1 != 0]`, `e_top = [w1 = m - 1]`,
Algorithm 3's `Decompose`/`UseHint` accept exactly these values of `u`, by hint class
`s in {-1, 0, +1}` (`s = 0`: no hint; `s = -1`: hint with `r0 > 0`, `w1 = r1 + 1`;
`s = +1`: hint with `r0 <= 0`, `w1 = r1 - 1`):

```
U(0)  = [ -gamma2 + e,      gamma2 ]
U(-1) = [ -2 gamma2 + e,   -gamma2 - 1 + e ]                                    (2.2)
U(+1) = [  gamma2 + 1,      2 gamma2 + e_top ]
```

The three intervals are disjoint, so `s` and the hint bit `h = s^2` are determined by
`(w1, u)`. The `e` and `e_top` corrections come from `q - 1 = m * 2 gamma2`: the top
residue class `r+ in (q - 1 - gamma2, q - 1]` decomposes to `r1 = 0` with `r0` shifted
by one (FIPS 204 Algorithm 36), which widens `U(0)` at `w1 = 0`, moves `U(-1)` by one
at `w1 = 0`, and lengthens `U(+1)` by one at `w1 = m - 1`. Writing `L(s)` and `H(s)` for
the endpoints of `U(s)` and `D(s) = H(s) - L(s)`, the degree-two interpolants on
`s in {-1, 0, 1}` are

```
L(s) = (-gamma2 + e) + s (3 gamma2 + 1 - e)/2 + s^2 (gamma2 + 1 - e)/2,
D(s) = (2 gamma2 - e) + s e_top/2            + s^2 (-gamma2 - 1 + e + e_top/2).      (2.3)
```

Both are integers at every integer `s` (the halves pair up as `s(s+1)/2`), and
`D(s) < 0` for every integer `|s| >= 2` (`D(+-2) <= -2 gamma2 + 6`), which Section 3
uses to pin `s` to `{-1, 0, 1}` without a separate Boolean check.

Integer lift: with centered `A` and `T` and `z` anywhere in its window,
`|A_i z_i| < l n * q/2 * 2^20 < 2^52.4`, `|q v| < 2^54` for the widest `V` window,
and every other committed quantity is below `2^21`, so every term of
every identity in Section 4 is below `p/2` for `p = 2^64 - 59`, and the field
identities are integer identities.

Relation to the Module-SIS reduction: the accepted set is inside the relaxed set
`|z| < 2^19`, `|u| < 2^19` that the earlier revision proved, which is itself inside
FIPS 204's own forgery bound `max(gamma1 - beta, 2 gamma2 + 1 + 2^(d-1) tau) =
724,481`. Exactness buys the equivalence with per-signature verification, not
additional unforgeability.

## 3. Witness tables and digits

Let `N` be the live record count (`1 <= N <= 256`), `N* = next_power_of_two(N)` the
padded count, `d_sig = log2 N*`, and the shared domain `{0,1}^(8 + d_sig)`: coefficient
index `j` in the first 8 variables, record `i` in the last `d_sig`, both least
significant bit first (Falcon's convention). A table has `256 * N*` logical cells and
is zero-extended to at least `2^13` physical cells (`zero_extension::pcs_length`).

A committed value `x` of a `t`-digit family with window `[lo, lo + 16^t - 1]` is
encoded as `t` balanced base-16 digits `a_0..a_{t-1} in [-8, 7]`:

```
x = sum_s 16^s a_s + C,   C = 8 (16^t - 1)/15 + lo.                             (3.1)
```

(All digits `-8` give `lo`, all `7` give `lo + 16^t - 1`.) Every digit table is a
width-4 polynomial of the `Fp64SignedWidth4` family. The families, per record:

| Family | per record | digits | window `[lo, hi]` | value | tables (44 / 65) |
| --- | ---: | ---: | --- | --- | ---: |
| `Z_m`, `m < l` | `l` | 5 | `[-Z_B, 2^20 - 1 - Z_B]` | `z_m` | 20 / 25 |
| `Zbar_m`, `m < l` | `l` | 5 | `[-Z_B, 2^20 - 1 - Z_B]` | `-z_m` | 20 / 25 |
| `A_kappa`, `kappa < k` | `k` | 5 | `[0, 2^20 - 1]` | `a_kappa = u_kappa - L(s_kappa)` | 20 / 30 |
| `B_kappa`, `kappa < k` | `k` | 5 | `[0, 2^20 - 1]` | `b_kappa = H(s_kappa) - u_kappa` | 20 / 30 |
| `S_kappa`, `kappa < k` | `k` | 1 | `[-8, 7]` | `s_kappa`, honest in `{-1, 0, 1}` | 4 / 6 |
| `V_kappa`, `kappa < k` | `k` | `t_V` = 7 / 8 | `[-2^(4 t_V - 1), 2^(4 t_V - 1) - 1]` | `v_kappa = (A z - u - T)_kappa / q` | 28 / 48 |
| `Sigma` | 1 | 2 | `[0, 255]` | `sigma = omega - weight(h)` at coefficient cell `j = 0`; the honest prover writes digit `0` elsewhere, and (4.4) reads cell 0 only | 2 / 2 |

The offsets `C` are `8 (16^5 - 1)/15 - Z_B` for `Z` and `Zbar` (428,247 / 35,149),
559,240 for `A` and `B`, 0 for `S`, 136 for `Sigma`, and 8,947,848 / 143,165,576 for
`V`.

Total: `SOURCE_COUNT = 10 l + 11 k + t_V k + 2` digit tables, 114 for ML-DSA-44 and
166 for ML-DSA-65, committed as ONE Akita group in this canonical order: `Z_0` digits
`0..4`, ..., `Z_{l-1}`, `Zbar_0..Zbar_{l-1}`, `A_0..A_{k-1}`, `B_0..B_{k-1}`,
`S_0..S_{k-1}`, `V_0..V_{k-1}`, `Sigma` digits `0, 1`. Source index
`s in [0, SOURCE_COUNT)`. `L`, `H`, `D` are evaluated per coefficient with that
coefficient's `e`, `e_top`.

What the windows and links establish (Section 4): `Z` gives `z >= -Z_B`, `Zbar` with
`z + zbar = 0` gives `z <= Z_B`; `A` and `B` with `a + b = D(s)` give `s in {-1, 0, 1}`
(any other digit value makes `D(s)` negative) and `u = a + L(s) in U(s)`; `Sigma >= 0`
with `weight + sigma = omega` gives `weight(h) <= omega`, where `weight = sum s^2 >= 0`
over the record's `k n` coefficients.

Completeness. Every signature FIPS 204 accepts MUST have a witness, so each window
has to hold the worst case of its value over all keys and all accepted signatures,
not the honest range. `Z`, `Zbar`, `A`, `B` and `Sigma` do by the bounds they prove.
For `V`, coefficientwise `|q v| <= l n (q - 1)/2 Z_B + (2 gamma2 + 1) + (q - 1)/2`,
which gives `|v| <= 67,068,408 < 2^27` for ML-DSA-44 and `|v| <= 335,418,200 < 2^31`
for ML-DSA-65. Hence `t_V = 7` and `t_V = 8`. Honest signatures stay near `2^24`,
but an accepted signature can lie far above that. `pkDecode` accepts every `t1`, and
under a key with `t1 = 0` the verifier computes `w'_approx = A z`, so every `z` of
accepted norm with no hint and `c_tilde = H(mu || w1Encode(HighBits(A z)))` is a
signature every FIPS 204 verifier accepts. A `z` whose signs follow one row of `A`
then reaches `|v| = 163,025,208 = 2^27.3` on an ML-DSA-65 matrix, above the seven
digits that cover honest signatures. The fixture `extreme_quotient_record` builds
this signature; the tests check that the independent wrapper accepts it, that its
witness exists, and that it aggregates and verifies beside honest records. The
implementation asserts the bound at compile time for each parameter set.

Padded records hold the witness of the all-zero signature on `w1 = 0`, `T = 0`,
`A = 0`: `z = zbar = 0`, `s = 0`, `a = b = gamma2`, `v = 0`, `sigma = omega`. Every
identity of Section 4 holds there with the same public tables (`e = e_top = 0`), so no
live-row selector is needed. The prover MUST natively verify each signature (Algorithm
3 in full) before committing, derive `s` from `u` by (2.2) and check it against the
signature's own hint bit, and reject any record whose derived values leave the
windows.

## 4. The three-stage PIOP

All instances are on the shared domain with `R = 8 + d_sig` rounds; there are no
inactive rounds and no `2^-k` lifts. Challenges and messages use `K = F_{p^2}`.
`eq`, `P_Z = Z(Z+1)`, `Q_8`, `Q_16^lo`, `Q_16^hi` are as in `falcon.md` Section 3.
Transcript order (Section 6): instance digest, commitment, then `tau_range in K^R`,
`tau_ring in K^R`, `psi in K^6`, `tau_hint in K^{d_sig}`, then the stages.

Public per-cell tables (both roles can form them from `w1`): `eq(tau_ring, x)`;
`rho(x) = eq(tau_hint, i(x))`, constant over the 256 coefficients of a record;
`delta_0(x) = [j(x) = 0]`, the indicator of coefficient cell 0, whose extension at a
point `r` is `prod_{t<8} (1 - r_t)`, and the product `rho(x) delta_0(x)`; the
class indicators `e_kappa(x)`, `e_top_kappa(x)` of coefficient `x` of `w1_kappa`; and the
products

```
Lambda1_kappa(x) = eq(tau_ring, x) (3 gamma2 + 1 - e_kappa(x))/2,
Lambda2_kappa(x) = eq(tau_ring, x) (gamma2 + 1 - e_kappa(x))/2,
Delta1_kappa(x)  = eq(tau_ring, x) e_top_kappa(x)/2,                                 (4.0)
Delta2_kappa(x)  = eq(tau_ring, x) (-gamma2 - 1 + e_kappa(x) + e_top_kappa(x)/2).
```

The verifier evaluates their multilinear extensions at a point `r` from three sums
per `kappa`, `O(k n N)` in all: `E_kappa = sum_x eq(tau_ring, x) e_kappa(x)`,
`Etilde_kappa(r) = sum_x eq(tau_ring, x) eq(r, x) e_kappa(x)`,
`Etilde_top_kappa(r) = sum_x eq(tau_ring, x) eq(r, x) e_top_kappa(x)`; for instance
`Lambda1_kappa(r) = (3 gamma2 + 1)/2 eq(tau_ring, r) - Etilde_kappa(r)/2` and
`Delta2_kappa(r) = (-gamma2 - 1) eq(tau_ring, r) + Etilde_kappa(r) + Etilde_top_kappa(r)/2`.
The multilinear extension of a product table is the sum above, not the product of
extensions; the prover folds each product table as one table.

**Stage 1 (degree 3, `SOURCE_COUNT` instances).** For every source `s`, basis16_product:
`0 = sum_x eq(tau_range, x) A_s^lo(x) A_s^hi(x)` with fresh `gamma^(1)_s`. Outputs:
`A_s^lo(r^(1)), A_s^hi(r^(1))` for every `s` (`2 SOURCE_COUNT` values).

**Stage 2 (degree 5, `2 SOURCE_COUNT` instances).** range_leaf, for every source: the `lo` and `hi`
claims of stage 1, `v_s^b = sum_x eq(r^(1), x) Q_16^b(P_s(x))`, fresh `gamma^(2)`.
Outputs: `P_s(r^(2))` for every `s` (`SOURCE_COUNT` values).

**Stage 3 (degree 3, `SOURCE_COUNT + l + k + 2` instances: 124 / 179).** In
`gamma^(3)` order: `SOURCE_COUNT` range_source_link instances
`P_s(r^(2)) = sum_x eq(r^(2), x) Z_s(x)(Z_s(x) + 1)`, then ring_relation, then
`z_link_m` for `m < l`, then `ab_link_kappa` for `kappa < k`, then hint_count. With `z_m, zbar_m, a_kappa, b_kappa, v_kappa` the affine digit combinations
(3.1), `s_kappa` the opened `S` table, `d_0, d_1` the `Sigma` digits, and `W_m` the public
weight table of Section 5:

```
ring_relation:
  sum_x [ sum_m W_m(x) z_m(x)
        - eq(tau_ring, x) sum_kappa psi_kappa ( a_kappa(x) + q v_kappa(x) )
        - sum_kappa psi_kappa ( Lambda1_kappa(x) s_kappa(x) + Lambda2_kappa(x) s_kappa(x)^2 ) ]
  = sum_kappa psi_kappa ( T_kappa(tau_ring) - gamma2 + E_kappa ),                    (4.1)

z_link_m:      sum_x eq(tau_ring, x) ( z_m(x) + zbar_m(x) ) = 0,                      (4.2)

ab_link_kappa: sum_x [ eq(tau_ring, x) ( a_kappa(x) + b_kappa(x) )
                     - Delta1_kappa(x) s_kappa(x) - Delta2_kappa(x) s_kappa(x)^2 ]
               = 2 gamma2 - E_kappa,                                                  (4.3)

hint_count:    sum_x [ rho(x) sum_kappa s_kappa(x)^2
                     + rho(x) delta_0(x) ( 16 d_1(x) + d_0(x) ) ] = omega - 136.           (4.4)
```

(4.1) is the cellwise identity `A z - (a + L(s)) - T = q v` with the public part of
`u`, `L_0 = -gamma2 + e`, moved to the right; `T_kappa(tau_ring)` is the multilinear
evaluation of the public centered table. (4.3) is `a + b = D(s)` with `D_0 = 2 gamma2
- e` on the right. (4.4) sums, per record, the hint weight over its `k n` cells and
`sigma - 136` read from its coefficient cell 0 only, weighted by `rho`;
`sum_i eq(tau_hint, i) = 1` over the padded record set gives the constant. The
selector `delta_0` is essential: without it the 255 other `Sigma` cells of a record,
which only the digit alphabet constrains, could pay for any hint weight up to `k n`.
The summands have individual degree at most 3 (`Lambda2 s s`, `Delta2 s s`, `rho s s`).
Each `m` and each `kappa` is its own instance so that no two rows can cancel.

Terminal: the prover sends the `SOURCE_COUNT` opened values `Z_s(r^(3))`; the verifier
recombines the family values, evaluates `eq(tau_ring, r^(3))`, `rho(r^(3)) =
eq(tau_hint, r^(3)_sig)`, `W_m(r^(3))` (Section 5) and the four tables of (4.0) at
`r^(3)`, and checks

```
final_claim = sum_s gamma^(3)_s eq(r^(2), r^(3)) Z_s(r^(3)) (Z_s(r^(3)) + 1)
  + gamma_ring [ sum_m W_m z_m - eq(tau_ring, r^(3)) sum_kappa psi_kappa (a_kappa + q v_kappa)
                 - sum_kappa psi_kappa (Lambda1_kappa s_kappa + Lambda2_kappa s_kappa^2) ]
  + sum_m gamma_{z,m} eq(tau_ring, r^(3)) (z_m + zbar_m)
  + sum_kappa gamma_{ab,kappa} [ eq(tau_ring, r^(3)) (a_kappa + b_kappa) - Delta1_kappa s_kappa - Delta2_kappa s_kappa^2 ]
  + gamma_hint [ rho(r^(3)) sum_kappa s_kappa^2 + rho(r^(3)) delta_0(r^(3)_coef) (16 d_1 + d_0) ],
```

all values at `r^(3)`. The input claims are the stage-2 images for the links, the
right-hand sides of (4.1), (4.3), (4.4), and `0` for (4.2). One Akita opening of the
single group at the physical point `r^(3) || 0^pad` authenticates the opened values.

**Soundness of the exact statement, given the digit predicates.** The Boolean-point
identities behind (4.1)-(4.4) hold with probability `1 - O(R / |K|)` per instance over
`tau_ring`, `tau_hint` and the batching coefficients. From the windows: `z_m, zbar_m,
a_kappa, b_kappa` are integers in their windows, `s_kappa in [-8, 7]`, `d_0, d_1 in
[-8, 7]`. (4.2) gives `|z| <= Z_B`. (4.3) with `a, b >= 0` gives `D(s) >= 0`, hence
`s in {-1, 0, 1}` by (2.3), and `0 <= a <= D(s)`, so `u = a + L(s) in U(s)`. (4.4)
with `s^2 in {0, 1}` and, at each record's coefficient cell 0, `sigma = 16 d_1 + d_0 +
136 in [0, 255]` gives `weight = omega - sigma <= omega`; the `Sigma` digits at the
other coefficients are range-checked and enter no identity. (4.1) gives `A z - u - T = q v` over the integers,
that is `w' = 2 gamma2 w1 + u mod q`, and (2.2) is precisely the set of `u` for which
`UseHint(s^2, w')` returns `w1`. So `(z, h = s^2)` satisfies (2.1). Conversely the
honest derivation of Section 3 satisfies every identity.

## 5. Public weights

With `tau_ring = (tau_coef in K^8, tau_sig in K^{d_sig})` and the negacyclic kernel of
`falcon.md` (8.1)-(8.2) at degree 256,

```
W_m(j, i) = eq(tau_sig, i) * sum_kappa psi_kappa K_{A_{i,kappa,m}, tau_coef}[j],   (5.1)
```

so that `sum_{j,i} W_m(j,i) z_m(j,i) = sum_i eq(tau_sig,i) sum_kappa psi_kappa
(A_{i,kappa,m} (*) z_{m,i})(tau_coef)`. Padded records have zero weights. The prover
materializes `W_m` with the factorized transform of (8.5)-(8.7) (`O(n log n)` per
`(i, kappa, m)`, `k l` transforms of length 256 per live record). The verifier evaluates
`W_m(r^(3))` without materialization: the carry trie (8.8)-(8.10) gives `Lambda_a`
for `a < 256` from `(tau_coef, r^(3)_coef)` once, then
`W_m(r^(3)) = sum_kappa psi_kappa sum_i eq(tau_sig,i) eq(r^(3)_sig,i) sum_a A_{i,kappa,m,a} Lambda_a`,
`O(k l n N)` field operations. `T_kappa(tau_ring)` is the multilinear evaluation of
the public centered table, `O(k n N)`. `A` entries are centered `i32`, not the `i16`
of Falcon. With a `SignerSet`, `A_i` is read from the set.

## 6. Transcript and wire (v1)

**Instance record.** The statement is fixed by the records digest

```
records = SHAKE256("aerie/mldsa/v1" || "/records" || parameter-set byte || LE64(N) ||
                   for each live record: pk_i || LE64(|m_i|) || m_i || w1_i, 32),
```

with the parameter-set byte 44 or 65; the prefix has a fixed length and every other
field is fixed-size or length-prefixed. The 163-byte instance record is

```
LE16(wire version = 1) || parameter-set byte || LE64(N) || LE64(N*) ||
LE64(SOURCE_COUNT) || LE64(physical variables) || records ||
setup-seed digest || catalog digest || catalog-row digest.
```

The first six fields fix the shape, hence the event order and every work difficulty
below. The three 32-byte identities are those of the Falcon instance: Akita's setup
seed, the whole schedule catalog and the selected row, so the commitment key and the
opening schedule are fixed before the first challenge. `records` fixes the signer
set, the messages and the revealed `w1`.

**Transcript.** The backend is Falcon's (`falcon.md` Section 10.1): the Jolt
transcript over Spongefish Blake2b512, one byte-string message per absorb, Akita's
exact per-limb sampler for `K`, and Akita's native proof-of-work transition before a
protected challenge. The session tag is ASCII `aerie/mldsa/v1/piop/blake2b`,
zero-padded to 32 bytes, and the instance slot holds the cSHAKE256 digest of the
record under the label `aerie/mldsa/v1/instance`. Events, in order:

| # | Site (prefix `aerie/mldsa/v1/`) | Kind | Size |
| ---: | --- | --- | --- |
| 0 | `instance` | absorb, the full instance record | 163 bytes |
| 1 | `commit` | absorb, the compressed group commitment | 256 bytes |
| 2 | `tau/range` | challenge | `R` elements |
| 3 | `tau/ring` | challenge | `R` elements |
| 4 | `psi` | challenge | `k` elements |
| 5 | `tau/hint` | challenge, absent as a draw when `d_sig = 0` | `d_sig` elements |
| per stage `s` | `stage{s}/gamma` | challenge | `m`, `2m`, `m + l + k + 2` elements |
| per round `t` | `stage{s}/round/{t}/message` | absorb | 3, 4, 3 elements |
| per round `t` | `stage{s}/round/{t}/challenge` | challenge | 1 element |
| per stage `s` | `stage{s}/terminal` | absorb | `2m`, `m`, `m` elements |
| last | `pcs/session` | export | 32 bytes |

with `m = SOURCE_COUNT`. Site names, counts and sizes are registry metadata: both
roles check every call against this plan and absorb none of it, so a missing, extra
or reordered event fails before it reaches the sponge. Every challenge site with a
positive debit carries scheduled work, one nonce per site; the debits and the work
bits of every shape are in [`mldsa-ledger.md`](mldsa-ledger.md). The export squeezes
32 bytes from a clone of the state after the stage-3 terminals and is the session of
the Akita opening, as Falcon derives it. A verifier accepts only if the plan was
consumed to its end and no nonce is left over.

**Wire.** Proof bytes, in order: the 16-byte magic `aerie/mldsa/v1` zero-padded,
`LE16(1)`, the parameter-set byte, `LE64(N)`, `LE64(N*)`, the `N` packed `w1` blocks,
the commitment payload (256 bytes), stage-1 rounds (`R x 3` `K`),
stage-1 terminals (`2 SOURCE_COUNT` `K`), stage-2 rounds (`R x 4` `K`), stage-2
terminals (`SOURCE_COUNT` `K`), stage-3 rounds (`R x 3` `K`), stage-3 terminals
(`SOURCE_COUNT` `K`), the work nonces in site order, `LE64(len)` and the Akita
opening bytes. A `K` element is two canonical LE64 limbs. A nonce is a canonical
unsigned LEB128 `u32` below `2^(g + 7)` for a site of `g` work bits; the nonces have
no count and no length prefix, the plan fixes how many there are.

A packed `w1` block holds, for each of the `k` polynomials, its 128 consecutive
field pairs `(a, b)` as the integers `a + m b < m^2`, each in `ceil(log2 m^2)` bits,
little-endian. For ML-DSA-65 (`m = 16`) a pair is one byte and the block is
`w1Encode(w1)` itself, 768 bytes. For ML-DSA-44 (`m = 44`) a pair takes 11 bits in
place of the 12 of two 6-bit fields and the block is 704 bytes. The verifier
unpacks a block to `w1Encode(w1)` before it hashes; the records digest and `c_tilde`
are always over the FIPS 204 encoding.

A decoder MUST reject, as malformed and before deriving anything: another magic,
version or parameter-set byte; `N = 0`, `N > 256` or `N*` other than the next power
of two; a `w1` pair of `m^2` or more; a non-canonical limb or nonce; a short frame;
and any byte after the opening. One byte string decodes to at most one proof and one
proof has one byte string. The format is not frozen: an incompatible change takes a
new version number.

## 7. Catalog and setup

The preset `Fp64SignedWidth4Mldsa` (same policy as `Fp64SignedWidth4`, family name
`aerie_fp64_signed_width4_mldsa`) holds single-group rows `(nv, 114)` and `(nv, 166)`
for `nv = 13..=16`: `N* <= 32` share the `2^13` physical floor of
`zero_extension::PCS_MIN_CELLS_LOG2`, then `N* = 64, 128, 256`. `MAX_RECORDS = 256`.
Rows are planned offline by the same `akita_planner::find_schedule` path as the Falcon
harness and shipped as `crates/aerie-pcs-config/src/schedules/aerie_fp64_signed_width4_mldsa.aks`.
The Falcon catalogs are untouched. Prover setup: `SetupRequirements::from_catalog` for
the selected row, `new_prover_setup`, `CpuBackend`, `prewarm`, one commit under this
catalog with no precommitted groups, one `batched_prove` opening. Verifier setup: the
seed-derived public matrix as `FalconVerifierSetup::new` builds it, with this
catalog. Batches of fewer than 33 records all pad to the floor, so their prover cost
is the floor's; a smaller floor would be a change to the shared Falcon constant and is
not made here.

## 8. Code layout

| path | role |
| --- | --- |
| `crates/aerie-mldsa-native` (`mldsa44`, `mldsa65`: one shared source compiled per row of FIPS 204 Table 1) | parameters, byte codecs (`pkDecode`, `sigDecode` with FIPS hint checks), SHAKE, `ExpandA`, NTT, `SampleInBall`, `Decompose`/`UseHint`, `w1Encode`, `T` derivation, the class table (2.2)-(2.3), the exact witness `(z, a, b, s, v, sigma)` (with `zbar = -z` laid out by the digit encoder) and its native check, digit encoding (3.1) with the per-family windows and the padded witness, `DecodedPublicKey` carrying the key bytes; feature `signer` pulls `mysten-mldsa-native-rs` for honest fixtures |
| `crates/aerie-pcs-config` | the `Fp64SignedWidth4Mldsa` preset, its `.aks`, and the regeneration test |
| `crates/aerie-mldsa` (`mldsa44`, `mldsa65`: `src/protocol/` compiled per parameter set) | the verifier and everything both roles share: records and `SignerSet` with raw or set keys, the records digest and instance record, the transcript plan and work schedule, the wire codec, the verifier's public weights (carry trie) and class evaluations, the verifier halves of stages 1-3 with the relation terminal of (4.1)-(4.4), `VerifierSetup` and `verify`. No prover crate is in its dependency closure. Feature `internals` exposes the protocol modules to the prover crate, the fuzz targets and tests; feature `prover` adds the prover's transcript role (nonce search) |
| `crates/aerie-mldsa/fuzz` | cargo-fuzz targets over the verifier-only graph: `wire_proof` (a frame decodes under at most one parameter set and re-encodes to itself) and `verify_proof` (any bytes are refused for the seed statements unless they are the seed proof), with honest seed proofs |
| `crates/aerie-prover/src/mldsa/` (feature `mldsa`), compiled as `aerie_prover::mldsa44` and `aerie_prover::mldsa65` | the prover: witness derivation from signatures, digit tables, prover setup, commit, the prover halves of stages 1-3 (reusing `kernels::{product_kernel, quartic_kernel, range_source_kernel}` and `source_tables::CodedSource`), the materialized public weights and class tables, the opening, and the protocol tests. It re-exports the verifier's surface |
| `crates/aerie-bench/benches/mldsa.rs` (feature `mldsa-bench`) | per parameter set: honest corpus from the Mysten wrapper (seeded keys, hedged signing with a seeded `rnd`, distinct messages), signer-set decoding, prove, verify with raw keys and with the set, on all threads and on one thread, byte breakdown, one TSV row per batch size |

Existing Falcon code is not modified. The ML-DSA crates reach the Falcon digit
kernels, transcript backend and zero extension through `aerie-falcon`'s `internals`
feature and, inside `aerie-prover`, through its crate-internal modules; the only
other changes are workspace manifests, CI lanes and the catalog harness.

## 9. Required tests

- Native: a signature from the wrapper verifies natively; the exact witness satisfies
  every identity of Section 4 at the Boolean level (`check_witness`); a flipped bit of
  `w1`, of `c_tilde`, or of `z` makes the native check fail;
  `w1Encode(UseHint(h, w'_approx))` equals the signer's bytes; the derived `s^2`
  equals the signature's decoded hint bit at every coefficient and `sum s^2 <= omega`.
- Class table: for every `w1 in [0, 15]` and every `u in [-2 gamma2 - 2, 2 gamma2 + 2]`,
  the class by (2.2) is `s` if and only if `UseHint(s^2, 2 gamma2 w1 + u mod q) = w1`
  with FIPS 204 `Decompose`, and no `u` has two classes (exhaustive, 16 x 2^20.3
  cases); `L`, `D` of (2.3) agree with the interval endpoints on `s in {-1, 0, 1}` and
  `D(s) < 0` on `s in [-8, 7] \ {-1, 0, 1}` for all four `(e, e_top)` combinations.
- Digits: encode/decode round trip on every family's window edges; the padded witness
  encodes and satisfies Section 4's identities.
- Protocol: prove/verify round trip at `N = 1, 2, 3, 8, 64, 256` with honest records,
  with raw keys and with a `SignerSet` (identical proof bytes); rejection when one `w1`
  byte, one committed digit, the message, or the public key of one record is changed
  after proving; rejection of a truncated proof; exactness negatives through the
  table-tamper hook: an `S` digit moved from `0` to `1` (or `-1`) with `a, b`
  unchanged, a `Sigma` digit raised so that the encoded slack exceeds `omega - weight`,
  and a `Zbar` digit edited so that `z + zbar != 0`, each rejected at stage 3; a
  slack raised at a record's cell 0 and compensated by a nonzero `Sigma` digit at
  another coefficient of the same record (rejected, since (4.4) reads cell 0 only);
  `s` outside `{-1, 0, 1}` with any `a, b` in window; `z = Z_B + 1` with `zbar` at its
  window floor; a moved hint; single-table edits of a padded row (each rejected), and
  the benign mirrored `(z, zbar)` edit of a padded row (accepted: padded rows have zero
  weights and name no record).
- Statement binding: a prover that commits to the witnesses of one batch and runs the
  protocol honestly for another statement (another `w1`, another message, another
  key), work included, is rejected at stage 3. The black-box edits above stop
  earlier, at the first work predicate, because they change every challenge.
- Transcript: both roles derive the same challenges and session; another instance
  record gives another stream; an out-of-order event, a wrong payload size, a wrong
  nonce, a non-canonical or out-of-range nonce and a trailing nonce are refused; the
  work bits of every shape equal those of `scripts/mldsa_ledger.py`.
- Hostile input: one flipped bit in any byte of a proof and every proper prefix of a
  proof is refused as malformed or as a failed check, never accepted, with no panic
  and no backend error (sampled by default, exhaustive under `--ignored`). The fuzz
  targets of `crates/aerie-mldsa/fuzz` hold the same line under coverage-guided
  mutation, in a build with no prover.
- Public weights: `W_m(r^(3))` from the trie equals the multilinear evaluation of the
  materialized table at small shapes; the (4.0) evaluations from the three sums equal
  the multilinear evaluations of the materialized product tables.

## 10. What a benchmark row reports

`records`, `padded`, `setup_ms`, `signer_setup_ms` (decoding the record's keys into
a `SignerSet` once, outside the per-batch timings), `prove_ms` (from raw records to
proof bytes, all threads), `verify_ms` (all threads) and `verify_1t_ms` (one thread),
both from raw public keys, messages and proof bytes and including `ExpandA`,
`verify_set_ms` and `verify_set_1t_ms` (the same from the `SignerSet`), `w1_bytes`,
`piop_bytes`, `pcs_bytes`, `proof_bytes`, and for comparison `signature_bytes`
(2,420 N or 3,309 N) and `bundle_bytes` (3,732 N or 5,261 N). Record the machine and
the fixture source.

Reference rows, Apple M2 Max, 12 threads, rustc 1.98.1, 2026-12-15, Akita pin
`65f48afd` (sizes will move when the pin does):

| set | `N` | proof bytes | `w1` / PIOP / PCS | signatures | prove ms | verify ms (1 thread) | with `SignerSet` (1 thread) |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| ML-DSA-44 | 1 | 78,868 | 704 / 8,900 / 69,264 | 2,420 | 201 | 5.3 (8.4) | 4.2 (8.1) |
| ML-DSA-44 | 32 | 101,557 | 22,528 / 9,714 / 69,315 | 77,440 | 308 | 6.1 (13.0) | 6.0 (10.8) |
| ML-DSA-44 | 128 | 169,442 | 90,112 / 10,040 / 69,290 | 309,760 | 371 | 9.4 (25.3) | 8.4 (18.9) |
| ML-DSA-44 | 256 | 259,743 | 180,224 / 10,204 / 69,315 | 619,520 | 464 | 13.5 (41.9) | 11.4 (28.7) |
| ML-DSA-65 | 1 | 82,996 | 768 / 12,227 / 70,001 | 3,309 | 240 | 5.5 (10.1) | 5.6 (10.0) |
| ML-DSA-65 | 32 | 107,585 | 24,576 / 13,043 / 69,966 | 105,888 | 404 | 6.8 (16.5) | 6.3 (13.7) |
| ML-DSA-65 | 128 | 181,693 | 98,304 / 13,370 / 70,019 | 423,552 | 489 | 10.0 (34.7) | 8.4 (22.4) |
| ML-DSA-65 | 256 | 280,137 | 196,608 / 13,531 / 69,998 | 847,104 | 624 | 13.4 (59.3) | 10.8 (36.5) |

The PIOP column includes the 35-byte header and the work nonces (56 bytes expected
at `N* = 256`). The aggregate is smaller than the signatures above about 47 records
for ML-DSA-44 and 33 for ML-DSA-65, and 2.4 and 3.0 times smaller at 256. It does not verify faster than the signatures
do: on one thread of the same machine, 256 plain verifications through the wrapper
take 9.4 ms (ML-DSA-44) and 15.3 ms (ML-DSA-65) with its portable backend, as built
in this workspace, and 3.7 ms and 6.2 ms with its assembly backend, as measured in
fastcrypto. The aggregate takes 41.9 ms and 59.3 ms from raw keys, of which the
Akita opening check alone is about 10 ms.

## 11. Known costs and follow-ups

- For ML-DSA-65 the exact statement costs 63 more digit tables than the relaxed one
  (166 against 103): `Zbar` (25), `B` (30), `S` (6) and `Sigma` (2) pay for `|z| <= Z_B`, the exact
  hint intervals and the hint weight. Proof bytes grow by about 4 KB of stage
  terminals; the Akita opening is flat in the table count.
- Mixed-radix windows would remove most of that: a base-8 digit (alphabet `[-4, 3]`,
  which the kernels already check for Falcon) lets the window size be `1 + 15 A + 7 B`
  rather than `1 + 15 A`, and `2 Z_B + 1 = 1,048,183` is reachable with four base-16
  and two base-8 digits, multipliers `(1, 5, 16, 256, 4096, 65,508)`. That removes
  `Zbar`. The hint intervals need per-cell window sizes (`2 gamma2 + 1 - e`,
  `gamma2`, `gamma2 + e_top`), reachable with per-cell public multipliers and two
  Boolean selectors in place of `S`, `A`, `B`. Not implemented.
- `V` is the largest family (28 / 48 tables) and only serves the integer lift. Its
  width is set by the worst case of Section 3, not by honest signatures.
- In-SNARK SHAKE256 (seven Keccak permutations per record for `c_tilde`, plus
  SampleInBall) would remove the `w1` blocks, at roughly ten times the
  committed cells of the lattice relation.
- Before any deployment: the open obligations of [`mldsa-ledger.md`](mldsa-ledger.md)
  Section 4, a verifier-only build, and an external review.
