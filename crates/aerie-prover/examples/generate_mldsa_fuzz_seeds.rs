//! Generate the deterministic seed proofs and statements of the ML-DSA
//! aggregate fuzz targets in a new directory.
//!
//! From the workspace root, run:
//!
//! ```text
//! cargo run --locked -p aerie-prover --release \
//!   --example generate_mldsa_fuzz_seeds \
//!   --features mldsa-fixtures -- OUTPUT_DIRECTORY
//! ```
//!
//! Exactly one output-directory argument is required. Its parent must exist,
//! and the output directory must not exist. Each proof is verified under a
//! standalone verifier setup before its files are written: the proof under
//! `seeds/wire_proof` and `seeds/verify_proof`, the public key and message
//! under `statements`.

use std::path::Path;

/// Fixture seed of the one-record batches.
const FIXTURE_SEED: u64 = 0x6d6c_f022;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let usage = "usage: generate_mldsa_fuzz_seeds OUTPUT_DIRECTORY";
    let output = args.next().ok_or(usage)?;
    if args.next().is_some() {
        return Err(usage.into());
    }
    let output = std::path::PathBuf::from(output);
    std::fs::create_dir(&output)?;
    for directory in ["seeds/wire_proof", "seeds/verify_proof", "statements"] {
        std::fs::create_dir_all(output.join(directory))?;
    }

    macro_rules! generate_for {
        ($set:ident, $name:literal) => {{
            use aerie_mldsa_native::$set::signer::honest_records;
            use aerie_mldsa_native::$set::{PublicKeyBytes, SignatureBytes};
            use aerie_prover::$set::{
                prove, verify, witnesses, ProverSetup, Record, VerifierSetup,
            };

            let (public_key, message, signature) = honest_records(1, FIXTURE_SEED)
                .pop()
                .expect("one honest record");
            let records = [Record::new(
                PublicKeyBytes::from(public_key),
                message.clone(),
            )];
            let signatures = [SignatureBytes::parse(&signature).expect("honest signature")];
            let witnesses = witnesses(&records, &signatures).expect("honest witness");
            let setup = ProverSetup::new(1).expect("minimum-record setup");
            let (proof, _) = prove(&records, &witnesses, &setup).expect("prove fuzz seed");
            let verifier = VerifierSetup::new(1).expect("standalone verifier setup");
            verify(&records, &proof, &verifier).expect("verify fuzz seed");
            write(&output, &format!("seeds/wire_proof/{}", $name), &proof);
            write(&output, &format!("seeds/verify_proof/{}", $name), &proof);
            write(&output, &format!("statements/{}.pk", $name), &public_key);
            write(&output, &format!("statements/{}.msg", $name), &message);
        }};
    }

    generate_for!(mldsa44, "mldsa44-v1");
    generate_for!(mldsa65, "mldsa65-v1");
    Ok(())
}

fn write(output: &Path, name: &str, bytes: &[u8]) {
    std::fs::write(output.join(name), bytes).expect("write fuzz seed file");
}
