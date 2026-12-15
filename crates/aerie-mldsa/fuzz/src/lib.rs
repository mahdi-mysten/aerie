//! Fuzz oracles of the ML-DSA aggregate, shared with the regression tests.

use std::sync::OnceLock;

use aerie_mldsa::{mldsa44, mldsa65, AggregationError};

/// Canonical wire oracle: a frame decodes under at most one parameter set,
/// and an accepted frame re-encodes to the same bytes.
pub fn check_wire_proof(data: &[u8]) {
    let mut accepted = 0;
    if let Ok(proof) = mldsa44::internals::wire::decode(data) {
        accepted += 1;
        assert_eq!(mldsa44::internals::wire::encode(&proof), data);
    }
    if let Ok(proof) = mldsa65::internals::wire::decode(data) {
        accepted += 1;
        assert_eq!(mldsa65::internals::wire::encode(&proof), data);
    }
    assert!(accepted <= 1, "one frame decoded under both parameter sets");
}

/// A refusal the verifier is allowed to return for hostile bytes. A backend
/// or statement-ingestion error would mean hostile input reached code that
/// trusts it.
fn is_refusal(error: &AggregationError) -> bool {
    matches!(
        error,
        AggregationError::MalformedProof(_)
            | AggregationError::ProofRejected { .. }
            | AggregationError::StatementMismatch(_)
            | AggregationError::UnsupportedBatch(_)
    )
}

macro_rules! verifier_oracle {
    ($name:ident, $set:ident, $seed:literal) => {
        fn $name(data: &[u8]) {
            const PUBLIC_KEY: &[u8] = include_bytes!(concat!("../statements/", $seed, ".pk"));
            const MESSAGE: &[u8] = include_bytes!(concat!("../statements/", $seed, ".msg"));
            const PROOF: &[u8] = include_bytes!(concat!("../seeds/verify_proof/", $seed));
            static STATE: OnceLock<($set::Record, $set::VerifierSetup)> = OnceLock::new();
            let (record, setup) = STATE.get_or_init(|| {
                (
                    $set::Record::parse(PUBLIC_KEY, MESSAGE).expect("seed statement"),
                    $set::VerifierSetup::new(1).expect("one-record verifier setup"),
                )
            });
            match $set::verify(core::slice::from_ref(record), data, setup) {
                // The proof system does not promise that a statement has
                // one proof, but nothing is known to produce a second one:
                // an accepted mutation is a finding to look at.
                Ok(_) => assert_eq!(data, PROOF, "a proof other than the seed verified"),
                Err(error) => assert!(is_refusal(&error), "unexpected error: {error:?}"),
            }
        }
    };
}

verifier_oracle!(verify_mldsa44, mldsa44, "mldsa44-v1");
verifier_oracle!(verify_mldsa65, mldsa65, "mldsa65-v1");

/// Verifier oracle: for the one-record statement of each seed, any byte
/// string is refused as malformed or rejected, without a panic and without
/// a backend error, unless it is the seed proof itself.
pub fn check_verify_proof(data: &[u8]) {
    verify_mldsa44(data);
    verify_mldsa65(data);
}

#[cfg(test)]
mod tests {
    use super::*;

    const SEEDS: [&[u8]; 2] = [
        include_bytes!("../seeds/wire_proof/mldsa44-v1"),
        include_bytes!("../seeds/wire_proof/mldsa65-v1"),
    ];

    #[test]
    fn seeds_pass_both_oracles() {
        for seed in SEEDS {
            check_wire_proof(seed);
            check_verify_proof(seed);
        }
    }

    #[test]
    fn mutated_seeds_are_refused() {
        for seed in SEEDS {
            for position in [0, 16, 18, 19, 40, seed.len() / 2, seed.len() - 1] {
                let mut mutated = seed.to_vec();
                mutated[position] ^= 1;
                check_wire_proof(&mutated);
                check_verify_proof(&mutated);
            }
            check_verify_proof(&seed[..seed.len() - 1]);
            check_verify_proof(&[]);
        }
    }
}
