# Aerie ML-DSA aggregate fuzzing

Two targets over the verifier-only crate, with no prover and no signer in
the build graph:

- `wire_proof` decodes arbitrary bytes under ML-DSA-44 and ML-DSA-65. A frame
  may decode under at most one parameter set, and an accepted frame must
  re-encode to the same bytes.
- `verify_proof` runs the whole verifier on arbitrary bytes for the
  one-record statement of each seed. Every input must be refused as
  malformed or rejected, with no panic and no backend error, unless it is
  the seed proof itself.

`seeds/` holds one deterministic, honestly generated proof per parameter set
at the smallest record count, named by set and wire version, and
`statements/` holds the public key and message each seed proves. Regenerate
all of them from the pinned prover and fixture dependencies:

```console
cargo run --locked -p aerie-prover --release \
  --example generate_mldsa_fuzz_seeds \
  --features mldsa-fixtures -- OUTPUT_DIRECTORY
```

The example requires `OUTPUT_DIRECTORY` not to exist and verifies every proof
before writing it; copy its `seeds` and `statements` directories over the
ones here afterwards. A wire, transcript or Akita revision change makes the
seeds stale: the regression tests of this crate then fail.

Run a target, seeded:

```console
cargo +nightly fuzz run wire_proof fuzz/corpus/wire_proof fuzz/seeds/wire_proof -- -max_len=131072
```
