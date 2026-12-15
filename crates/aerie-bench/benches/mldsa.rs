//! Roundtrip harness for the experimental ML-DSA-44 and ML-DSA-65 aggregate of
//! `specs/mldsa.md` (wire v1): one TSV row per batch size with the
//! Section 10 columns.
//!
//! The proof shows the exact FIPS 204 Algorithm 3 statement for every
//! record: `|z|_inf <= gamma1 - beta - 1`, hint weight at most `omega`, and
//! `UseHint(h, A z - c t1 2^d) = w1`, under the empty context string. Each
//! record reveals `w1Encode(w1)` (768 bytes) in the proof and the verifier
//! recomputes the challenge natively; the digit tables of Section 3 (114 for
//! ML-DSA-44, 166 for ML-DSA-65) are committed as one Akita group. The
//! soundness accounting is in `specs/mldsa-ledger.md`; the wire is not
//! frozen and nothing here has been reviewed externally.
//!
//! Usage:
//! ```text
//! cargo bench -p aerie-bench --features mldsa-bench --bench mldsa -- 8 128 256
//! cargo bench -p aerie-bench --features mldsa-bench --bench mldsa -- mldsa44 256
//! ```
//!
//! `mldsa44` and `mldsa65` select a parameter set; with neither, both run,
//! ML-DSA-44 first. Batch sizes default to `8 128 256`. The catalog ends at 256 records
//! (`MAX_RECORDS`); a larger request is rejected before anything runs. The
//! first run at a size signs an honest corpus through the Mysten wrapper
//! (seeded keys and hedging randomness, distinct messages) and caches it
//! under `target/honest-fixtures/mldsa<set>-<n>.bin`; later runs reload it.
//! Either way every record is verified through the wrapper before anything
//! is timed. `AERIE_HONEST_FIXTURE_DIR` selects another cache directory. The
//! seeded keys are benchmark material, never key material.
//!
//! `setup_ms` is the reusable prover setup of the batch shape.
//! `signer_setup_ms` decodes the batch's distinct keys into a `SignerSet`
//! once (`ExpandA`, the centered `A`, `t1 2^d`, `tr`), outside every other
//! timing. `prove_ms` runs from raw public keys, messages and signature
//! bytes to proof bytes on all threads. `verify_ms` and `verify_1t_ms` run
//! from raw public keys, messages and proof bytes, `ExpandA` included, on
//! all threads and inside a one-thread Rayon pool; `verify_set_ms` and
//! `verify_set_1t_ms` verify the same proof bytes from records that name
//! their keys in the set. Each row is followed on stderr by the byte
//! breakdown `w1_bytes / piop_bytes / pcs_bytes / total` and by the prover
//! and verifier stage splits. Peak RSS is best measured externally, e.g.
//! `/usr/bin/time -l` on macOS.

use std::env;
use std::error::Error;
use std::io;

// Both sets compile `mldsa/suite.rs` on purpose; `duplicate_mod` is allowed
// for these two modules only.
#[allow(clippy::duplicate_mod)]
#[path = "mldsa/set44.rs"]
mod set44;
#[allow(clippy::duplicate_mod)]
#[path = "mldsa/set65.rs"]
mod set65;

const DEFAULT_SIZES: [usize; 3] = [8, 128, 256];
/// The record cap of both parameter sets (`specs/mldsa.md` Section 7).
const MAX_RECORDS: usize = 256;
const _: () = assert!(DEFAULT_SIZES[2] == MAX_RECORDS);
const USAGE: &str =
    "Usage: mldsa [--bench] [mldsa44|mldsa65 ...] [batch-size ...]   (1 <= batch-size <= 256)";

/// Name the global Rayon workers used by the benchmark.
fn configure_rayon() -> Result<(), io::Error> {
    rayon::ThreadPoolBuilder::new()
        .thread_name(|index| format!("aerie-rayon-{index}"))
        .build_global()
        .map_err(|error| io::Error::other(error.to_string()))
}
fn parse_sizes(arguments: &[String]) -> Result<Vec<usize>, String> {
    if arguments.is_empty() {
        return Ok(DEFAULT_SIZES.to_vec());
    }
    arguments
        .iter()
        .map(|argument| match argument.parse::<usize>() {
            Ok(records) if (1..=MAX_RECORDS).contains(&records) => Ok(records),
            Ok(records) if records > MAX_RECORDS => Err(format!(
                "batch size {records} exceeds the {MAX_RECORDS}-record cap of the ML-DSA \
                 catalog (specs/mldsa.md Section 7)"
            )),
            _ => Err(format!(
                "batch size must be a positive integer, got {argument:?}"
            )),
        })
        .collect()
}
fn main() -> Result<(), Box<dyn Error>> {
    // Cargo passes `--bench` to a harness-less bench binary.
    let mut arguments = env::args()
        .skip(1)
        .filter(|argument| argument != "--bench")
        .collect::<Vec<_>>();
    if arguments
        .iter()
        .any(|argument| argument == "--help" || argument == "-h")
    {
        println!("{USAGE}");
        return Ok(());
    }
    let selected = |name: &str| arguments.iter().any(|argument| argument == name);
    let (run44, run65) = match (selected("mldsa44"), selected("mldsa65")) {
        (false, false) => (true, true),
        chosen => chosen,
    };
    arguments.retain(|argument| argument != "mldsa44" && argument != "mldsa65");
    let sizes = parse_sizes(&arguments).unwrap_or_else(|error| {
        eprintln!("error: {error}\n{USAGE}");
        std::process::exit(2);
    });
    configure_rayon()?;
    let one_thread = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .thread_name(|_| "aerie-mldsa-verifier-single".to_owned())
        .build()?;
    if run44 {
        set44::run(&sizes, &one_thread)?;
    }
    if run65 {
        set65::run(&sizes, &one_thread)?;
    }
    Ok(())
}
