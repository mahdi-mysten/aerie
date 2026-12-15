# aerie-mldsa-native

Native ML-DSA-65 (FIPS 204, category 3) handling for the experimental
aggregate of [`specs/mldsa.md`](../../specs/mldsa.md): fixed-size codecs for
public keys (1,952 bytes), signatures (3,309 bytes) and `w1Encode(w1)` (768
bytes), the SHAKE derivations, `ExpandA`, the NTT, `SampleInBall`,
`Decompose`/`UseHint`, the public targets `T`, the hint class table
(2.2)-(2.3), the exact witness `(z, a, b, s, v, sigma)` with its native
check, and the 160 balanced base-16 digit tables of Section 3.

Signature parsing is strict: the hint block must pass the `HintBitUnpack`
checks. `exact_witness` runs FIPS 204 Algorithm 3 in full (the `z` bound, the
recomputed `c_tilde`), derives each coefficient's hint class from (2.2),
refuses a class that contradicts the signature's own hint bit, and refuses
any value outside its family's window. `check_witness` verifies every
identity of Section 4 over the integers. Only the empty context string is
supported.

The `signer` feature adds `mysten-mldsa-native-rs` for reproducible honest
fixtures (seeded keys, hedged signing with a seeded `rnd`) and the wrapper's
verifier as the oracle of `tests/native.rs`:

```sh
cargo test -p aerie-mldsa-native --release --features signer
```

The crate has no proof system code.
