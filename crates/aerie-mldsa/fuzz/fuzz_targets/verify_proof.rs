#![no_main]
use aerie_mldsa_fuzz::check_verify_proof;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    check_verify_proof(data);
});
