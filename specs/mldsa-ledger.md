# ML-DSA aggregation ledger

This ledger records the soundness accounting of the ML-DSA aggregate of
[`mldsa.md`](mldsa.md) for ML-DSA-44 and ML-DSA-65 at every admitted batch,
$`1\leq N\leq256`$: the PIOP field sites with their work, the audited Akita
catalog rows, and the obligations that are still open. It follows
[`falcon-ledger.md`](falcon-ledger.md) and reuses its rules and its audit code
wherever the two protocols agree.

**Status.** The numbers below are derived by
[`scripts/mldsa_ledger.py`](scripts/mldsa_ledger.py) and pinned by tests. They
are not a proof. The Falcon paper proves a 128-bit classical-ROM knowledge rate
for Falcon's protocol and Falcon's four-group layout; no such theorem has been
written for this protocol. Section 4 lists what a proof and an external review
still have to close.

The challenge field is $`K=\mathbb F_{p^2}`$ with $`p=2^{64}-59`$, as for
Falcon. $`R=8+d_{\rm sig}`$ is the number of rounds of every stage, $`m`$ the
number of digit tables (114 for ML-DSA-44, 166 for ML-DSA-65), and $`k,l`$ the
dimensions of FIPS 204 Table 1.

## 1. PIOP sites and debits

Every field challenge is one transcript event. Its debit is charged by the rule
of `falcon.md` Section 10.1: a zero-check point of $`v`$ variables costs
$`v/|K|`$, a vector of $`n`$ independent batching weights costs $`n/|K|`$, and a
sumcheck round challenge costs its round degree over $`|K|`$.

| Site | Challenges | What it protects | Debit numerator |
| --- | ---: | --- | ---: |
| `tau/range` | $`R`$ | zero-check point of the $`m`$ `basis16_product` claims of stage 1 | $`R`$ |
| `tau/ring` | $`R`$ | zero-check point of (4.1), (4.2), (4.3) | $`R`$ |
| `psi` | $`k`$ | batches the $`k`$ rows of the ring relation (4.1) | $`k`$ |
| `tau/hint` | $`d_{\rm sig}`$ | batches the per-record hint count (4.4) | $`d_{\rm sig}`$ |
| `stage1/gamma` | $`m`$ | batches the stage-1 instances | $`m`$ |
| `stage2/gamma` | $`2m`$ | batches the two `range_leaf` claims per table | $`2m`$ |
| `stage3/gamma` | $`m+l+k+2`$ | batches the source links and (4.1) to (4.4) | $`m+l+k+2`$ |
| `stage{1,2,3}/round/t/challenge` | 1 each | one sumcheck round | 3, 5, 3 |

The tables are committed before `tau/range`, and each batching vector is drawn
after the claims it combines are fixed. A zero-check point is shared by several
claims without a multiplier: the prover gains only if every false claim
vanishes at the point, which is at most the probability that one of them does.
`tau/hint` has no challenge at $`N^*=1`$, where the selector $`\rho`$ is the
constant one.

Each site with a positive debit $`e`$ carries the least work $`g\geq0`$ with
$`2^{128}e\leq2^g`$, evaluated over the exact $`|K|=(2^{64}-59)^2`$, through
Akita's native proof-of-work transition on the PIOP stream. A vector is one
event and one nonce. The verifier derives every difficulty from the instance
record; no proof byte can change one. The round messages, the terminal values
and the commitment are absorbed and carry no work.

The unground interactive numerator, kept as an algebraic check and not as the
deployed term, is $`2R+d_{\rm sig}+4+11R=13R+d_{\rm sig}+4`$: two zero-check
points, the hint point, four batching draws at one each, and rounds of degree
$`3+5+3`$. It is 220 at $`N^*=256`$.

## 2. Tables

Work bits per site, the nonce bytes they add to a proof, the expected number of
work hashes of an honest prover, and, per catalog row, the Akita planner
estimates and the SIS occurrence counts. `python3 specs/scripts/mldsa_ledger.py
--check` fails when these tables are stale.

<!-- BEGIN MLDSA LEDGER TABLES -->
| Set | $`N^*`$ | Rounds | tau (range, ring) | psi | tau hint | gamma (S1, S2, S3) | round (S1, S2, S3) | Protected sites | Nonce bytes, worst | Nonce bytes, expected | Expected work hashes | Unground numerator |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: |
| ML-DSA-44 | 1 | 8 | 4 | 3 | 0 | 7, 8, 7 | 2, 3, 2 | 30 | 61 | 31.3 | 680 | 108 |
| ML-DSA-44 | 2 | 9 | 4 | 3 | 1 | 7, 8, 7 | 2, 3, 2 | 34 | 69 | 35.3 | 698 | 122 |
| ML-DSA-44 | 4 | 10 | 4 | 3 | 2 | 7, 8, 7 | 2, 3, 2 | 37 | 75 | 38.3 | 716 | 136 |
| ML-DSA-44 | 8 | 11 | 4 | 3 | 2 | 7, 8, 7 | 2, 3, 2 | 40 | 81 | 41.3 | 732 | 150 |
| ML-DSA-44 | 16 | 12 | 4 | 3 | 3 | 7, 8, 7 | 2, 3, 2 | 43 | 87 | 44.3 | 752 | 164 |
| ML-DSA-44 | 32 | 13 | 4 | 3 | 3 | 7, 8, 7 | 2, 3, 2 | 46 | 93 | 47.3 | 768 | 178 |
| ML-DSA-44 | 64 | 14 | 4 | 3 | 3 | 7, 8, 7 | 2, 3, 2 | 49 | 99 | 50.3 | 784 | 192 |
| ML-DSA-44 | 128 | 15 | 4 | 3 | 3 | 7, 8, 7 | 2, 3, 2 | 52 | 105 | 53.3 | 800 | 206 |
| ML-DSA-44 | 256 | 16 | 5 | 3 | 4 | 7, 8, 7 | 2, 3, 2 | 55 | 111 | 56.4 | 856 | 220 |
| ML-DSA-65 | 1 | 8 | 4 | 3 | 0 | 8, 9, 8 | 2, 3, 2 | 30 | 63 | 32.0 | 1,192 | 108 |
| ML-DSA-65 | 2 | 9 | 4 | 3 | 1 | 8, 9, 8 | 2, 3, 2 | 34 | 71 | 36.0 | 1,210 | 122 |
| ML-DSA-65 | 4 | 10 | 4 | 3 | 2 | 8, 9, 8 | 2, 3, 2 | 37 | 77 | 39.0 | 1,228 | 136 |
| ML-DSA-65 | 8 | 11 | 4 | 3 | 2 | 8, 9, 8 | 2, 3, 2 | 40 | 83 | 42.0 | 1,244 | 150 |
| ML-DSA-65 | 16 | 12 | 4 | 3 | 3 | 8, 9, 8 | 2, 3, 2 | 43 | 89 | 45.0 | 1,264 | 164 |
| ML-DSA-65 | 32 | 13 | 4 | 3 | 3 | 8, 9, 8 | 2, 3, 2 | 46 | 95 | 48.0 | 1,280 | 178 |
| ML-DSA-65 | 64 | 14 | 4 | 3 | 3 | 8, 9, 8 | 2, 3, 2 | 49 | 101 | 51.0 | 1,296 | 192 |
| ML-DSA-65 | 128 | 15 | 4 | 3 | 3 | 8, 9, 8 | 2, 3, 2 | 52 | 107 | 54.0 | 1,312 | 206 |
| ML-DSA-65 | 256 | 16 | 5 | 3 | 4 | 8, 9, 8 | 2, 3, 2 | 55 | 113 | 57.0 | 1,368 | 220 |

| Catalog row (variables, tables) | Payload estimate | Setup field elements | Fold levels | SIS occurrences: Inner; Outer; Open; Compression | $`\log_2`$ of the conditional CWSS sum |
| --- | ---: | ---: | ---: | --- | ---: |
| (13, 114) | 72,159 B | 1,926,144 | 7 | 35: 7; 6; 6; 16 | -120.90 |
| (14, 114) | 72,159 B | 1,926,144 | 7 | 35: 7; 6; 6; 16 | -120.88 |
| (15, 114) | 72,159 B | 1,926,144 | 7 | 35: 7; 6; 6; 16 | -120.88 |
| (16, 114) | 72,159 B | 1,926,144 | 7 | 35: 7; 6; 6; 16 | -120.88 |
| (13, 166) | 72,891 B | 2,804,736 | 7 | 35: 7; 6; 6; 16 | -119.37 |
| (14, 166) | 72,891 B | 2,804,736 | 7 | 35: 7; 6; 6; 16 | -119.37 |
| (15, 166) | 72,891 B | 2,804,736 | 7 | 35: 7; 6; 6; 16 | -119.36 |
| (16, 166) | 72,891 B | 2,804,736 | 7 | 35: 7; 6; 6; 16 | -119.36 |
<!-- END MLDSA LEDGER TABLES -->

## 3. PCS and lattice assumptions

One group holds all $`m`$ digit tables and one Akita opening at
$`r^{(3)}\Vert0^{\rm pad}`$ discharges the $`m`$ stage-3 terminal values. The
catalog family `aerie_fp64_signed_width4_mldsa` has the eight rows above, the
width-4 policy of Falcon under its own family name. Every row is planned and
validated by Akita at the pinned revision; the audit
[`scripts/mldsa_pcs_catalog_audit.json`](scripts/mldsa_pcs_catalog_audit.json)
is written from the artifact the runtime loads, and a test fails when the two
differ.

- **SIS instances.** Every matrix of every row references Akita's current Q64
  SIS tables under the policy `Quantum169BitADPS16`, the same gate as the
  Falcon rows. Each row has 35 occurrences (7 inner, 6 outer, 6 open, 16
  compression). As in the Falcon audit, the estimator gate is not converted
  into a concrete MSIS advantage here.
- **Field sites of the opening.** Akita derives its own work plan from the
  schedule and the opening layout and binds it into its instance descriptor.
  The root batch of the $`m`$ evaluation claims is charged $`m/|K|`$ and
  ground with 7 bits (114 tables) or 8 bits (166 tables); the test
  `akita_prices_the_root_evaluation_batch_at_the_table_count` reads this from
  Akita's plan. The whole native plan has 451 or 472 runs.
- **Conditional CWSS sums.** The last column is the diagnostic of
  `falcon-ledger.md` Section 3: the sum over folds of claims times live blocks
  over challenge support, plus the terminal term. It is larger than Falcon's
  because the root fold carries $`m`$ claims instead of at most four. Under the
  indexed-coordinate accounting of the Falcon paper this sum is not the
  deployed per-query rate; whether that accounting carries over to a group of
  $`m`$ polynomials is open obligation 2 below.
- **Identities.** The instance record binds the digest of Akita's setup seed,
  the catalog digest and the digest of the selected catalog row, so a proof is
  tied to one commitment key and one schedule before the first challenge.

## 4. Open obligations

1. **A written soundness proof of the PIOP.** `mldsa.md` Section 4 argues that
   the digit windows and the instances (4.1) to (4.4) force the exact FIPS 204
   statement. That argument has to become a theorem with the debits of
   Section 1, in the extraction-tree model the Falcon paper uses.
2. **The PCS term for one group of 114 or 166 polynomials.** The Falcon
   extraction bound is stated for Falcon's layout. The per-fold coordinate
   counts of these rows are larger and need the same analysis, or a layout
   with fewer claims per fold.
3. **The hash assumptions.** The records digest is SHAKE256 with a 32-byte
   output and the PIOP stream is Blake2b through Spongefish, both modelled as
   random oracles at 128 classical bits. The native recomputation of `mu` and
   of the challenge uses the hashes of FIPS 204 unchanged.
4. **The statement.** The proof shows that a valid signature exists for every
   record; it does not bind signature bytes. A caller that counts signers must
   reject duplicate public keys itself (`mldsa.md` Section 2).
5. **External review.** None of this has been audited, and the wire format is
   not frozen.

## 5. Reproduction

```
python3 specs/scripts/mldsa_ledger.py --check
cargo test -p aerie-pcs-config --release --test mldsa_catalog_regen
cargo test -p aerie-pcs-config --release --test schedule_catalog_regen mldsa_ledger_audit_matches_catalog
cargo test -p aerie-mldsa --release --features prover,parallel
cargo test -p aerie-prover --release --features mldsa,aerie-mldsa-native/signer mldsa
```
