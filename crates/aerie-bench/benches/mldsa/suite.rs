//! The ML-DSA roundtrip rows of `benches/mldsa.rs` for one parameter set.
//!
//! Compiled once per set by `set44.rs` and `set65.rs`, which name the
//! matching `aerie-mldsa-native` and `aerie-prover` modules as
//! `super::native` and `super::prover`.

use std::collections::{HashMap, HashSet};
use std::env;
use std::error::Error;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::time::Instant;

use super::native::params::{
    NAME, PARAMETER_SET, PUBLIC_KEY_BYTES, SIGNATURE_BYTES, W1_WIRE_BYTES,
};
use super::native::signer::{honest_records, wrapper_verifies};
use super::native::{PublicKeyBytes, SignatureBytes};
use super::prover::{
    prove, verify, witnesses, ProveMetrics, ProverSetup, Record, SignerSet, VerifierSetup,
    VerifyMetrics, MAX_RECORDS, SOURCE_COUNT,
};
use rayon::prelude::*;

/// Names the column set below; a new column set is a new schema.
const BENCHMARK_SCHEMA: &str = "aerie-mldsa-exact-v0";
const _: () = assert!(MAX_RECORDS == crate::MAX_RECORDS);
const HONEST_FIXTURE_SEED: u64 = 0x6d6c_6473_6136_3576;
/// Cache layout: magic, `LE64(seed)`, `LE64(count)`, then per record the
/// public key, the signature and the length-prefixed message.
fn fixture_magic() -> Vec<u8> {
    format!("aerie-mldsa{PARAMETER_SET}-honest-v1").into_bytes()
}
/// Section 10 comparison: what a verifier receives per record without
/// aggregation, a signature alone or the `pk || signature` bundle.
const BUNDLE_BYTES: usize = PUBLIC_KEY_BYTES + SIGNATURE_BYTES;

struct Corpus {
    records: Vec<Record>,
    signatures: Vec<SignatureBytes>,
    path: PathBuf,
    cache_hit: bool,
    source_ms: f64,
}

/// The batch's distinct keys decoded once into a [`SignerSet`], with every
/// record renamed to its index in the set: how a validator set that signs
/// repeatedly presents a batch. `check_corpus` rejects a repeated key, so
/// the set holds one key per record here; the index map keeps the renaming
/// right for any corpus.
struct Signers {
    set: SignerSet,
    records: Vec<Record>,
    /// `SignerSet::new` alone, the decode that the per-batch timings skip.
    setup_ms: f64,
}

/// Section 10 timings of one batch, in milliseconds, in column order.
struct Timings {
    setup: f64,
    signer_setup: f64,
    prove: f64,
    verify: f64,
    verify_1t: f64,
    verify_set: f64,
    verify_set_1t: f64,
}

/// The four verifications of one proof: raw keys and set keys, each on all
/// threads and on one thread.
struct Verifications {
    raw: VerifyMetrics,
    raw_1t: VerifyMetrics,
    set: VerifyMetrics,
    set_1t: VerifyMetrics,
}

impl Verifications {
    fn all(&self) -> [VerifyMetrics; 4] {
        [self.raw, self.raw_1t, self.set, self.set_1t]
    }
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("aerie-bench crate must be inside the workspace crates directory")
        .to_path_buf()
}

fn fixture_path(records: usize) -> PathBuf {
    let directory = env::var_os("AERIE_HONEST_FIXTURE_DIR").map_or_else(
        || workspace_root().join("target/honest-fixtures"),
        PathBuf::from,
    );
    directory.join(format!("mldsa{PARAMETER_SET}-{records}.bin"))
}

fn elapsed_ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1.0e3
}

fn milliseconds(nanoseconds: u128) -> f64 {
    nanoseconds as f64 / 1.0e6
}

/// Run one measured step and return its result with the wall time.
fn timed<T, E>(step: impl FnOnce() -> Result<T, E>) -> Result<(T, f64), E> {
    let start = Instant::now();
    let value = step()?;
    Ok((value, elapsed_ms(start)))
}

fn take<'a>(bytes: &mut &'a [u8], length: usize) -> Result<&'a [u8], io::Error> {
    if bytes.len() < length {
        return Err(io::Error::other("honest fixture cache is truncated"));
    }
    let (head, tail) = bytes.split_at(length);
    *bytes = tail;
    Ok(head)
}

fn take_u64(bytes: &mut &[u8]) -> Result<u64, io::Error> {
    Ok(u64::from_le_bytes(
        take(bytes, 8)?.try_into().expect("eight bytes"),
    ))
}

fn encode_corpus(
    records: &[Record],
    signatures: &[SignatureBytes],
) -> Result<Vec<u8>, Box<dyn Error>> {
    let mut encoded = Vec::new();
    encoded.extend_from_slice(&fixture_magic());
    encoded.extend_from_slice(&HONEST_FIXTURE_SEED.to_le_bytes());
    encoded.extend_from_slice(&u64::try_from(records.len())?.to_le_bytes());
    for (record, signature) in records.iter().zip(signatures) {
        encoded.extend_from_slice(record.public_key().as_bytes());
        encoded.extend_from_slice(signature.as_bytes());
        encoded.extend_from_slice(&u64::try_from(record.message().len())?.to_le_bytes());
        encoded.extend_from_slice(record.message());
    }
    Ok(encoded)
}

fn decode_corpus(
    mut bytes: &[u8],
    records: usize,
) -> Result<(Vec<Record>, Vec<SignatureBytes>), Box<dyn Error>> {
    let magic = fixture_magic();
    if take(&mut bytes, magic.len())? != magic {
        return Err(io::Error::other("honest fixture cache has an invalid header").into());
    }
    if take_u64(&mut bytes)? != HONEST_FIXTURE_SEED
        || usize::try_from(take_u64(&mut bytes)?)? != records
    {
        return Err(io::Error::other("honest fixture cache has another seed or batch size").into());
    }
    let mut parsed = Vec::with_capacity(records);
    let mut signatures = Vec::with_capacity(records);
    for _ in 0..records {
        let public_key = PublicKeyBytes::parse(take(&mut bytes, PUBLIC_KEY_BYTES)?)?;
        let signature = SignatureBytes::parse(take(&mut bytes, SIGNATURE_BYTES)?)?;
        let length = usize::try_from(take_u64(&mut bytes)?)?;
        let message = take(&mut bytes, length)?.to_vec();
        parsed.push(Record::new(public_key, message));
        signatures.push(signature);
    }
    if !bytes.is_empty() {
        return Err(io::Error::other("honest fixture cache has trailing bytes").into());
    }
    Ok((parsed, signatures))
}

fn load_or_generate(records: usize) -> Result<Corpus, Box<dyn Error>> {
    let path = fixture_path(records);
    let start = Instant::now();
    if path.is_file() {
        let (parsed, signatures) = decode_corpus(&fs::read(&path)?, records)?;
        return Ok(Corpus {
            records: parsed,
            signatures,
            path,
            cache_hit: true,
            source_ms: elapsed_ms(start),
        });
    }
    let (parsed, signatures) = honest_records(records, HONEST_FIXTURE_SEED)
        .into_iter()
        .map(|(public_key, message, signature)| {
            Ok((
                Record::new(PublicKeyBytes::from(public_key), message),
                SignatureBytes::parse(&signature)?,
            ))
        })
        .collect::<Result<(Vec<_>, Vec<_>), super::native::Error>>()?;
    let source_ms = elapsed_ms(start);
    let parent = path
        .parent()
        .ok_or_else(|| io::Error::other("honest fixture cache path has no parent"))?;
    fs::create_dir_all(parent)?;
    // Write-then-rename so a killed run never leaves a half-written cache.
    let temporary = path.with_extension(format!("tmp-{}", std::process::id()));
    fs::write(&temporary, encode_corpus(&parsed, &signatures)?)?;
    fs::rename(&temporary, &path)?;
    Ok(Corpus {
        records: parsed,
        signatures,
        path,
        cache_hit: false,
        source_ms,
    })
}

/// Distinct keys and messages, and FIPS 204 Algorithm 3 through the wrapper
/// on every record. Runs before timing, so a stale or corrupt cache cannot
/// pass as a benchmark result.
fn check_corpus(corpus: &Corpus) -> Result<(), io::Error> {
    if corpus.records.len() != corpus.signatures.len() {
        return Err(io::Error::other(
            "honest fixture record and signature counts differ",
        ));
    }
    let keys = corpus
        .records
        .iter()
        .map(|record| record.public_key().as_bytes())
        .collect::<HashSet<_>>();
    let messages = corpus
        .records
        .iter()
        .map(Record::message)
        .collect::<HashSet<_>>();
    if keys.len() != corpus.records.len() || messages.len() != corpus.records.len() {
        return Err(io::Error::other(
            "honest fixture repeats a public key or a message",
        ));
    }
    let refused = corpus
        .records
        .par_iter()
        .zip(&corpus.signatures)
        .position_any(|(record, signature)| {
            !wrapper_verifies(
                record.public_key().as_bytes(),
                record.message(),
                signature.as_bytes(),
            )
        });
    match refused {
        Some(index) => Err(io::Error::other(format!(
            "the wrapper refused honest record {index}"
        ))),
        None => Ok(()),
    }
}

fn decode_signers(records: &[Record]) -> Signers {
    let mut keys: Vec<PublicKeyBytes> = Vec::new();
    let mut index_of: HashMap<&[u8], usize> = HashMap::new();
    let indices = records
        .iter()
        .map(|record| {
            let bytes: &[u8] = record.public_key().as_bytes();
            *index_of.entry(bytes).or_insert_with(|| {
                keys.push(record.public_key().clone());
                keys.len() - 1
            })
        })
        .collect::<Vec<_>>();
    let start = Instant::now();
    let set = SignerSet::new(&keys);
    let setup_ms = elapsed_ms(start);
    let records = records
        .iter()
        .zip(&indices)
        .map(|(record, &index)| {
            set.record(index, record.message().to_vec())
                .expect("signer in the set")
        })
        .collect();
    Signers {
        set,
        records,
        setup_ms,
    }
}

/// Both roles and both key forms report the same bytes and padded shape.
fn check_accounting(
    proof_len: usize,
    padded: usize,
    prove_metrics: &ProveMetrics,
    verifications: &Verifications,
) -> Result<(), io::Error> {
    let breakdown = [
        prove_metrics.w1_bytes,
        prove_metrics.piop_bytes,
        prove_metrics.pcs_bytes,
        prove_metrics.proof_bytes,
    ];
    let consistent = breakdown[..3].iter().sum::<usize>() == proof_len
        && breakdown[3] == proof_len
        && prove_metrics.padded_records == padded
        && verifications.all().iter().all(|metrics| {
            [
                metrics.w1_bytes,
                metrics.piop_bytes,
                metrics.pcs_bytes,
                metrics.proof_bytes,
            ] == breakdown
                && metrics.padded_records == padded
        });
    if consistent {
        Ok(())
    } else {
        Err(io::Error::other(
            "prover and verifier byte accounting disagree",
        ))
    }
}

fn report(
    records: usize,
    padded: usize,
    timings: &Timings,
    prove_metrics: &ProveMetrics,
    verifications: &Verifications,
) {
    println!(
        "{records}\t{padded}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t\
         {}\t{}\t{}\t{}\t{}\t{}",
        timings.setup,
        timings.signer_setup,
        timings.prove,
        timings.verify,
        timings.verify_1t,
        timings.verify_set,
        timings.verify_set_1t,
        prove_metrics.w1_bytes,
        prove_metrics.piop_bytes,
        prove_metrics.pcs_bytes,
        prove_metrics.proof_bytes,
        records * SIGNATURE_BYTES,
        records * BUNDLE_BYTES,
    );
    eprintln!(
        "# byte_breakdown records={records} w1_bytes={} piop_bytes={} pcs_bytes={} total={}",
        prove_metrics.w1_bytes,
        prove_metrics.piop_bytes,
        prove_metrics.pcs_bytes,
        prove_metrics.proof_bytes,
    );
    eprintln!(
        "# prove_stages records={records} native={:.1} tables={:.1} commit={:.1} weights={:.1} \
         stage1={:.1} stage2={:.1} stage3={:.1} pcs_prove={:.1} encode={:.1} total={:.1}",
        milliseconds(prove_metrics.native_ns),
        milliseconds(prove_metrics.tables_ns),
        milliseconds(prove_metrics.commit_ns),
        milliseconds(prove_metrics.weights_ns),
        milliseconds(prove_metrics.stage1_ns),
        milliseconds(prove_metrics.stage2_ns),
        milliseconds(prove_metrics.stage3_ns),
        milliseconds(prove_metrics.pcs_prove_ns),
        milliseconds(prove_metrics.encode_ns),
        milliseconds(prove_metrics.total_ns),
    );
    for (label, all_threads, one_thread) in [
        ("verify_stages", verifications.raw, verifications.raw_1t),
        ("verify_set_stages", verifications.set, verifications.set_1t),
    ] {
        eprintln!(
            "# {label} records={records} targets={:.1} stages={:.1} pcs={:.1} total={:.1} \
             one_thread: targets={:.1} stages={:.1} pcs={:.1} total={:.1}",
            milliseconds(all_threads.target_derivation_ns),
            milliseconds(all_threads.stage_verify_ns),
            milliseconds(all_threads.pcs_verify_ns),
            milliseconds(all_threads.total_ns),
            milliseconds(one_thread.target_derivation_ns),
            milliseconds(one_thread.stage_verify_ns),
            milliseconds(one_thread.pcs_verify_ns),
            milliseconds(one_thread.total_ns),
        );
    }
}

fn run_batch(records: usize, one_thread: &rayon::ThreadPool) -> Result<(), Box<dyn Error>> {
    let corpus = load_or_generate(records)?;
    eprintln!(
        "# honest inputs: records={records} source={} source_ms={:.1} cache={} \
         (fixture acquisition and the wrapper check are outside timing)",
        if corpus.cache_hit {
            "canonical-cache"
        } else {
            "wrapper-keygen-sign"
        },
        corpus.source_ms,
        corpus.path.display(),
    );
    check_corpus(&corpus)?;

    let (setup, setup_ms) = timed(|| ProverSetup::new(records))?;
    let padded = setup.shape().padded;
    // The verifier's own seed-derived matrix, not the prover's copy.
    let (verifier, verifier_setup_ms) = timed(|| VerifierSetup::new(records))?;
    eprintln!("# verifier_setup records={records} verifier_setup_ms={verifier_setup_ms:.1}");
    let signers = decode_signers(&corpus.records);
    eprintln!(
        "# signer_set records={records} keys={} signer_setup_ms={:.1}",
        signers.set.len(),
        signers.setup_ms,
    );

    let ((proof, prove_metrics), prove_ms) = timed(|| {
        let derived = witnesses(&corpus.records, &corpus.signatures)?;
        prove(&corpus.records, &derived, &setup)
    })?;

    let (raw, verify_ms) = timed(|| verify(&corpus.records, &proof, &verifier))?;
    let (raw_1t, verify_1t_ms) =
        one_thread.install(|| timed(|| verify(&corpus.records, &proof, &verifier)))?;
    let (set, verify_set_ms) = timed(|| verify(&signers.records, &proof, &verifier))?;
    let (set_1t, verify_set_1t_ms) =
        one_thread.install(|| timed(|| verify(&signers.records, &proof, &verifier)))?;
    let verifications = Verifications {
        raw,
        raw_1t,
        set,
        set_1t,
    };
    check_accounting(proof.len(), padded, &prove_metrics, &verifications)?;

    let timings = Timings {
        setup: setup_ms,
        signer_setup: signers.setup_ms,
        prove: prove_ms,
        verify: verify_ms,
        verify_1t: verify_1t_ms,
        verify_set: verify_set_ms,
        verify_set_1t: verify_set_1t_ms,
    };
    report(records, padded, &timings, &prove_metrics, &verifications);
    Ok(())
}

/// The rows of this parameter set: the header, one row per batch size and
/// the fixture note.
pub fn run(sizes: &[usize], one_thread: &rayon::ThreadPool) -> Result<(), Box<dyn Error>> {
    println!("# benchmark_schema\t{BENCHMARK_SCHEMA}");
    println!("# rustc\t{}", env!("AERIE_BENCH_RUSTC"));
    println!("# akita_rev\t{}", env!("AERIE_BENCH_AKITA_REV"));
    println!("# git_revision\t{}", env!("AERIE_BENCH_BUILD_REVISION"));
    println!("# rayon_threads\t{}", rayon::current_num_threads());
    println!("# parameter_set\t{NAME}");
    println!("# record_cap\t{MAX_RECORDS}");
    println!(
        "# statement\texact FIPS 204 Algorithm 3 per record: |z|_inf <= gamma1 - beta - 1, \
         hint weight <= omega, UseHint(h, A z - c t1 2^d) = w1; empty context; w1Encode(w1) \
         revealed per record and the challenge recomputed natively; {SOURCE_COUNT} digit tables in one \
         Akita group; wire v1, not frozen, no external review"
    );
    println!(
        "records\tpadded\tsetup_ms\tsigner_setup_ms\tprove_ms\tverify_ms\tverify_1t_ms\t\
         verify_set_ms\tverify_set_1t_ms\tw1_bytes\tpiop_bytes\tpcs_bytes\tproof_bytes\t\
         signature_bytes\tbundle_bytes"
    );
    println!("# w1_bytes_per_record\t{W1_WIRE_BYTES}");
    for &records in sizes {
        run_batch(records, one_thread)?;
    }
    println!(
        "# honest {NAME} fixtures: distinct wrapper-generated keypairs and messages, hedged \
         signatures under a seeded rnd, each accepted by the wrapper (FIPS 204 Algorithm 3) \
         before timing; deterministic benchmark randomness is not production key material"
    );
    Ok(())
}
