//! The ML-DSA PIOP transcript (`specs/mldsa.md` Section 6).
//!
//! The backend is the one Falcon uses, through the same adapters: the Jolt
//! transcript over Spongefish Blake2b, one byte-string message per absorb,
//! Akita's exact per-limb field sampler, and Akita's proof-of-work
//! transition before a protected challenge. This module owns what is
//! specific to ML-DSA: the protocol tag, the ordered event plan of one
//! shape, and the work bits of every field site (`specs/mldsa-ledger.md`).
//!
//! Site names, atom counts and payload sizes are local registry metadata.
//! They pin the order and shape of what both roles feed the sponge and are
//! never absorbed: a missing, extra or reordered event is an error before it
//! reaches the state. The instance record fixes the shape, so it fixes the
//! plan and every difficulty; proof bytes cannot change either.

use aerie_falcon::protocol::instance::digest;
use aerie_falcon::protocol::stage::evaluate_compressed;
use aerie_falcon::protocol::transcript::{
    ChallengeSource, NativeState, NativeVerifier, PioTranscript, TranscriptOrderError,
};
#[cfg(feature = "prover")]
use akita_transcript::ProverChannel;
#[cfg(feature = "prover")]
use akita_transcript::TranscriptSponge;
use akita_transcript::{nonce_encoded_len, NonceAtom, GRINDING_NONCE_SLACK_BITS};
use jolt_field::ExtField as _;
use jolt_transcript::{protocol_tag, verifier_transcript};
#[cfg(feature = "prover")]
use jolt_transcript::{prover_transcript, ProverTranscript as _, Transcript as _};
use spongefish::{DuplexSpongeInterface as _, NargReader};

use super::native::params::K;
use super::statement::INSTANCE_BYTES;
use super::wire::{
    COMMITMENT_BYTES, COMMITMENT_COEFFICIENTS, STAGE1_TERMINALS, STAGE2_TERMINALS, STAGE3_TERMINALS,
};
use super::{stage3, Shape, SOURCE_COUNT};
use aerie_falcon::error::{AggregationError as Error, MalformedProof};
use aerie_falcon::substrate::OpeningField as E;

/// The Spongefish session tag of the ML-DSA PIOP stream.
pub const PIOP_PROTOCOL_TAG: [u8; 32] = protocol_tag(b"aerie/mldsa/v1/piop/blake2b");
/// Customization label of the instance digest.
pub const INSTANCE_LABEL: &str = "aerie/mldsa/v1/instance";

pub const INSTANCE_SITE: &str = "aerie/mldsa/v1/instance";
pub const COMMIT_SITE: &str = "aerie/mldsa/v1/commit";
pub const TAU_RANGE_SITE: &str = "aerie/mldsa/v1/tau/range";
pub const TAU_RING_SITE: &str = "aerie/mldsa/v1/tau/ring";
pub const PSI_SITE: &str = "aerie/mldsa/v1/psi";
pub const TAU_HINT_SITE: &str = "aerie/mldsa/v1/tau/hint";
pub const PCS_SESSION_SITE: &str = "aerie/mldsa/v1/pcs/session";

/// One sumcheck stage as the plan sees it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Stage {
    pub name: &'static str,
    /// Degree of the round polynomial, the debit numerator of a round
    /// challenge.
    pub degree: usize,
    /// Coefficients sent per round. Stages one and three send the
    /// compressed cubic; stage two sends the compressed quartic left after
    /// the equality factor is divided out.
    pub message: usize,
    /// Independent batching weights drawn before the first round.
    pub gammas: usize,
    /// Values absorbed after the last round.
    pub terminals: usize,
}

pub const STAGE1: Stage = Stage {
    name: "stage1",
    degree: 3,
    message: 3,
    gammas: SOURCE_COUNT,
    terminals: STAGE1_TERMINALS,
};
pub const STAGE2: Stage = Stage {
    name: "stage2",
    degree: 5,
    message: 4,
    gammas: 2 * SOURCE_COUNT,
    terminals: STAGE2_TERMINALS,
};
pub const STAGE3: Stage = Stage {
    name: "stage3",
    degree: 3,
    message: 3,
    gammas: stage3::GAMMA_COUNT,
    terminals: STAGE3_TERMINALS,
};
pub const STAGES: [Stage; 3] = [STAGE1, STAGE2, STAGE3];

impl Stage {
    #[must_use]
    pub fn gamma_site(self) -> String {
        format!("aerie/mldsa/v1/{}/gamma", self.name)
    }

    #[must_use]
    pub fn terminal_site(self) -> String {
        format!("aerie/mldsa/v1/{}/terminal", self.name)
    }

    fn message_site(self, round: usize) -> String {
        format!("aerie/mldsa/v1/{}/round/{round}/message", self.name)
    }

    fn challenge_site(self, round: usize) -> String {
        format!("aerie/mldsa/v1/{}/round/{round}/challenge", self.name)
    }
}

const P: u128 = (1_u128 << 64) - 59;
const FIELD: u128 = P * P;
/// `2^128 - |K|`, without representing `2^128`.
const FIELD_DEFICIT: u128 = u128::MAX - FIELD + 1;

/// The least `g >= 0` with `2^128 * debit / |K| <= 2^g`, over the exact
/// `|K| = (2^64 - 59)^2`: the rule of `falcon.md` Section 10.1.
///
/// `2^128 = |K| + deficit` and `debit * deficit < |K|`, so the left side
/// lies strictly between `debit` and `debit + 1` and the answer is the
/// least `g` with `2^g >= debit + 1`. A power-of-two debit therefore needs
/// one more bit than it would if `|K|` were rounded up to `2^128`.
#[must_use]
pub const fn work_bits(debit: usize) -> u8 {
    if debit == 0 {
        return 0;
    }
    assert!((debit as u128) * FIELD_DEFICIT < FIELD);
    (debit + 1).next_power_of_two().ilog2() as u8
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Absorb,
    Challenge,
    Export,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Event {
    site: String,
    kind: Kind,
    atoms: usize,
    bytes: usize,
    /// Work bits of a challenge; zero for the other kinds.
    work: u8,
}

fn absorb(site: impl Into<String>, atoms: usize, bytes: usize) -> Event {
    Event {
        site: site.into(),
        kind: Kind::Absorb,
        atoms,
        bytes,
        work: 0,
    }
}

/// A vector of `count` extension challenges whose extraction-tree debit is
/// `debit / |K|`. An empty vector draws nothing and needs no work.
fn challenge(site: impl Into<String>, count: usize, debit: usize) -> Event {
    Event {
        site: site.into(),
        kind: Kind::Challenge,
        atoms: count,
        bytes: 16 * count,
        work: if count == 0 { 0 } else { work_bits(debit) },
    }
}

/// The ordered events of one shape. Debits: a zero-check point of `v`
/// variables costs `v`, a vector of `m` independent batching weights costs
/// `m`, a round challenge costs the round degree.
fn plan(shape: Shape) -> Vec<Event> {
    let rounds = shape.rounds();
    let mut events = vec![
        absorb(INSTANCE_SITE, 1, INSTANCE_BYTES),
        absorb(COMMIT_SITE, COMMITMENT_COEFFICIENTS, COMMITMENT_BYTES),
        challenge(TAU_RANGE_SITE, rounds, rounds),
        challenge(TAU_RING_SITE, rounds, rounds),
        challenge(PSI_SITE, K, K),
        challenge(TAU_HINT_SITE, shape.record_vars(), shape.record_vars()),
    ];
    for stage in STAGES {
        events.push(challenge(stage.gamma_site(), stage.gammas, stage.gammas));
        for round in 0..rounds {
            events.push(absorb(
                stage.message_site(round),
                stage.message,
                16 * stage.message,
            ));
            events.push(challenge(stage.challenge_site(round), 1, stage.degree));
        }
        events.push(absorb(
            stage.terminal_site(),
            stage.terminals,
            16 * stage.terminals,
        ));
    }
    events.push(Event {
        site: PCS_SESSION_SITE.to_owned(),
        kind: Kind::Export,
        atoms: 1,
        bytes: 32,
        work: 0,
    });
    events
}

/// Work bits of the protected sites of one shape, in transcript order: one
/// nonce per entry on the wire.
#[must_use]
pub fn work_plan(shape: Shape) -> Vec<u8> {
    plan(shape)
        .into_iter()
        .map(|event| event.work)
        .filter(|&work| work != 0)
        .collect()
}

/// Split the work nonces of `shape` off the front of `reader`: one canonical
/// unsigned LEB128 `u32` below `2^(g + 7)` per protected site, with no count
/// and no length prefix. The predicate itself is checked during replay.
pub fn take_work<'a>(reader: &mut &'a [u8], shape: Shape) -> Result<&'a [u8], Error> {
    let start = *reader;
    let mut rest = start;
    for work in work_plan(shape) {
        let nonce = NargReader::new(rest)
            .read::<NonceAtom>()
            .map_err(|_| Error::MalformedProof(MalformedProof::NonceEncoding))?
            .into_inner();
        if u64::from(nonce) >= 1_u64 << (work + GRINDING_NONCE_SLACK_BITS) {
            return Err(MalformedProof::NonceEncoding.into());
        }
        rest = &rest[nonce_encoded_len(nonce)..];
    }
    *reader = rest;
    Ok(&start[..start.len() - rest.len()])
}

/// The prover's native channel: it searches each nonce and records it.
#[cfg(feature = "prover")]
pub struct ProverWork(ProverChannel);

#[cfg(feature = "prover")]
impl NativeState for ProverWork {
    fn public_message(&mut self, bytes: &[u8]) {
        self.0.append_bytes(bytes);
    }

    fn sponge_clone(&self) -> TranscriptSponge {
        self.0.duplex_sponge_state.clone()
    }

    fn squeeze(&mut self, bytes: &mut [u8]) {
        self.0.duplex_sponge_state.squeeze(bytes);
    }

    fn apply_work(&mut self, difficulty: u8) -> Result<(), TranscriptOrderError> {
        self.0
            .grind(u32::from(difficulty))
            .map_err(|_| TranscriptOrderError::WorkSearch { difficulty })
    }
}

/// The plan cursor over one role's native state.
pub struct Transcript<S: NativeState> {
    state: S,
    plan: Vec<Event>,
    next: usize,
}

impl<S: NativeState> Transcript<S> {
    /// Absorb the full instance record as event 0. Its digest already sits
    /// in the Spongefish instance slot.
    fn start(
        shape: Shape,
        record: &[u8; INSTANCE_BYTES],
        state: S,
    ) -> Result<Self, TranscriptOrderError> {
        let mut this = Self {
            state,
            plan: plan(shape),
            next: 0,
        };
        this.absorb_proof(INSTANCE_SITE, 1, record)?;
        Ok(this)
    }

    fn take(
        &mut self,
        site: &str,
        kind: Kind,
        atoms: usize,
        bytes: usize,
    ) -> Result<u8, TranscriptOrderError> {
        let index = self.next;
        let event = self
            .plan
            .get(index)
            .filter(|event| event.site == site && event.kind == kind)
            .ok_or(TranscriptOrderError::EventOrder { index })?;
        if event.atoms != atoms || event.bytes != bytes {
            return Err(TranscriptOrderError::EventShape);
        }
        self.next += 1;
        Ok(event.work)
    }

    /// The Akita session of the opening: 32 bytes squeezed from a clone of
    /// the state after the stage-three terminals, so the PIOP stream itself
    /// ends there.
    pub fn pcs_session(&mut self) -> Result<[u8; 32], TranscriptOrderError> {
        self.take(PCS_SESSION_SITE, Kind::Export, 1, 32)?;
        let mut sponge = self.state.sponge_clone();
        let mut session = [0; 32];
        sponge.squeeze(&mut session);
        Ok(session)
    }

    fn complete(&self) -> Result<(), TranscriptOrderError> {
        if self.next == self.plan.len() {
            Ok(())
        } else {
            Err(TranscriptOrderError::Incomplete { index: self.next })
        }
    }
}

#[cfg(feature = "prover")]
impl Transcript<ProverWork> {
    pub fn prover(
        shape: Shape,
        record: &[u8; INSTANCE_BYTES],
    ) -> Result<Self, TranscriptOrderError> {
        let state = prover_transcript(
            &PIOP_PROTOCOL_TAG,
            &digest(INSTANCE_LABEL.as_bytes(), record),
        );
        Self::start(shape, record, ProverWork(state))
    }

    /// The work nonces of the finished stream, in site order.
    pub fn finish(self) -> Result<Vec<u8>, TranscriptOrderError> {
        self.complete()?;
        Ok(self.state.0.narg_string().to_vec())
    }
}

impl Transcript<NativeVerifier> {
    pub fn verifier(
        shape: Shape,
        record: &[u8; INSTANCE_BYTES],
        work: &[u8],
    ) -> Result<Self, TranscriptOrderError> {
        let state = verifier_transcript(
            &PIOP_PROTOCOL_TAG,
            &digest(INSTANCE_LABEL.as_bytes(), record),
            &[],
        );
        Self::start(shape, record, NativeVerifier::from_state(state, work))
    }

    /// Every planned event ran and every supplied nonce was consumed.
    pub fn finish(self) -> Result<(), TranscriptOrderError> {
        self.complete()?;
        self.state.check_work_eof()
    }
}

impl<S: NativeState> ChallengeSource for Transcript<S> {
    fn challenge_extensions(
        &mut self,
        site: &str,
        count: usize,
    ) -> Result<Vec<E>, TranscriptOrderError> {
        let bytes = count
            .checked_mul(16)
            .ok_or(TranscriptOrderError::EventShape)?;
        let work = self.take(site, Kind::Challenge, count, bytes)?;
        if work != 0 {
            self.state.apply_work(work)?;
        }
        (0..count)
            .map(|_| {
                let c0 = self.state.sample_base()?;
                let c1 = self.state.sample_base()?;
                Ok(E::from_base_slice(&[c0, c1]))
            })
            .collect()
    }
}

impl<S: NativeState> PioTranscript for Transcript<S> {
    fn absorb_proof(
        &mut self,
        site: &str,
        atom_count: usize,
        payload: &[u8],
    ) -> Result<(), TranscriptOrderError> {
        self.take(site, Kind::Absorb, atom_count, payload.len())?;
        self.state.public_message(payload);
        Ok(())
    }
}

/// Absorb one round message and draw its challenge.
pub fn append_round(
    transcript: &mut impl PioTranscript,
    stage: Stage,
    round: usize,
    message: &[E],
) -> Result<E, Error> {
    transcript.absorb_extensions(&stage.message_site(round), message)?;
    Ok(transcript.challenge_extensions(&stage.challenge_site(round), 1)?[0])
}

/// Replay an ordinary compressed sumcheck, returning its point and terminal
/// claim for the relation-specific check.
pub fn verify_stage(
    messages: &[[E; 3]],
    rounds: usize,
    mut claim: E,
    transcript: &mut impl PioTranscript,
    stage: Stage,
) -> Result<(Vec<E>, E), Error> {
    if messages.len() != rounds {
        return Err(MalformedProof::StageShape.into());
    }
    let mut point = Vec::with_capacity(rounds);
    for (round, &message) in messages.iter().enumerate() {
        let challenge = append_round(transcript, stage, round, &message)?;
        claim = evaluate_compressed(message, claim, challenge);
        point.push(challenge);
    }
    Ok((point, claim))
}

#[cfg(all(test, feature = "prover"))]
mod tests {
    use aerie_falcon::protocol::grinding::PiopGrindingPlan;
    use aerie_falcon::protocol::FalconDegree;

    use super::super::MAX_RECORDS;
    use super::*;

    fn shapes() -> impl Iterator<Item = Shape> {
        (0..=MAX_RECORDS.trailing_zeros()).map(|log| Shape::new(1 << log).expect("shape"))
    }

    /// The rule is Falcon's: the two implementations agree wherever both
    /// are defined, and the exact-cardinality corner costs one extra bit.
    #[test]
    fn work_bits_follow_the_falcon_rule() {
        let falcon = PiopGrindingPlan::for_shape(FalconDegree::Falcon512, 8).expect("plan");
        assert_eq!(falcon.sumcheck, [3, 5, 3].map(|d| u32::from(work_bits(d))));
        assert_eq!(falcon.mu, u32::from(work_bits(8)));
        assert_eq!(falcon.tau, u32::from(work_bits(falcon.rounds)));
        for (debit, bits) in [
            (0, 0),
            (1, 1),
            (2, 2),
            (3, 2),
            (4, 3),
            (7, 3),
            (8, 4),
            (255, 8),
        ] {
            assert_eq!(work_bits(debit), bits, "debit {debit}");
        }
    }

    #[test]
    fn plan_matches_the_ledger_counts() {
        for shape in shapes() {
            let rounds = shape.rounds();
            let events = plan(shape);
            // instance, commitment, four openers, then per stage one gamma,
            // two events per round and one terminal, then the export.
            assert_eq!(events.len(), 6 + 3 * (2 + 2 * rounds) + 1);
            let protected = 3 + usize::from(shape.record_vars() != 0) + 3 + 3 * rounds;
            assert_eq!(work_plan(shape).len(), protected);
            assert_eq!(STAGES.map(|stage| stage.degree), [3, 5, 3]);
            let sites: std::collections::BTreeSet<_> =
                events.iter().map(|event| event.site.as_str()).collect();
            assert_eq!(sites.len(), events.len(), "a site is used once");
        }
    }

    /// `specs/scripts/mldsa_ledger.py` derives the plan on its own, with
    /// exact rationals; both must give the same work bits at every shape of
    /// this parameter set.
    #[test]
    fn work_plan_matches_the_ledger_script() {
        let script = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../specs/scripts/mldsa_ledger.py");
        let output = std::process::Command::new("python3")
            .arg(script)
            .arg("--work-plan")
            .output()
            .expect("run the ledger script");
        assert!(
            output.status.success(),
            "ledger script failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let text = String::from_utf8(output.stdout).expect("UTF-8 plan");
        let mut checked = 0;
        for line in text.lines() {
            let mut fields = line
                .split_whitespace()
                .map(|field| field.parse::<usize>().expect("unsigned field"));
            if fields.next() != Some(usize::from(super::super::PARAMETER_SET)) {
                continue;
            }
            let padded = fields.next().expect("padded record count");
            let bits: Vec<u8> = fields
                .map(|bits| u8::try_from(bits).expect("work bits"))
                .collect();
            let shape = Shape::new(padded).expect("shape");
            assert_eq!(work_plan(shape), bits, "N* = {padded}");
            checked += 1;
        }
        assert_eq!(checked, shapes().count());
    }

    fn record(byte: u8) -> [u8; INSTANCE_BYTES] {
        [byte; INSTANCE_BYTES]
    }

    /// Run the whole plan on one role, feeding fixed payloads.
    fn run<S: NativeState>(transcript: &mut Transcript<S>, shape: Shape) -> (Vec<E>, [u8; 32]) {
        let mut drawn = Vec::new();
        let rounds = shape.rounds();
        transcript
            .absorb_proof(COMMIT_SITE, COMMITMENT_COEFFICIENTS, &[7; COMMITMENT_BYTES])
            .expect("commitment");
        for (site, count) in [
            (TAU_RANGE_SITE, rounds),
            (TAU_RING_SITE, rounds),
            (PSI_SITE, K),
            (TAU_HINT_SITE, shape.record_vars()),
        ] {
            drawn.extend(
                transcript
                    .challenge_extensions(site, count)
                    .expect("opener"),
            );
        }
        for stage in STAGES {
            let gammas = transcript
                .challenge_extensions(&stage.gamma_site(), stage.gammas)
                .expect("gamma");
            drawn.extend(gammas);
            for round in 0..rounds {
                let message = vec![drawn[round]; stage.message];
                drawn.push(append_round(transcript, stage, round, &message).expect("round"));
            }
            let terminals = vec![drawn[0]; stage.terminals];
            transcript
                .absorb_extensions(&stage.terminal_site(), &terminals)
                .expect("terminal");
        }
        let session = transcript.pcs_session().expect("session");
        (drawn, session)
    }

    #[test]
    fn prover_and_verifier_agree_and_every_nonce_is_needed() {
        for shape in [1, 2, 256].map(|n| Shape::new(n).expect("shape")) {
            let mut prover = Transcript::prover(shape, &record(1)).expect("prover");
            let (challenges, session) = run(&mut prover, shape);
            let work = prover.finish().expect("complete");

            let mut rest = work.as_slice();
            assert_eq!(take_work(&mut rest, shape).expect("canonical"), work);
            assert_eq!(rest, [0u8; 0]);

            let mut verifier = Transcript::verifier(shape, &record(1), &work).expect("verifier");
            assert_eq!(run(&mut verifier, shape), (challenges.clone(), session));
            verifier.finish().expect("complete");

            // Another instance record gives another stream.
            let mut other = Transcript::prover(shape, &record(2)).expect("prover");
            let (other_challenges, other_session) = run(&mut other, shape);
            assert_ne!(other_challenges, challenges);
            assert_ne!(other_session, session);

            // A trailing nonce byte is refused at the end of the plan.
            let mut long = work.clone();
            long.push(0);
            let mut verifier = Transcript::verifier(shape, &record(1), &long).expect("verifier");
            run(&mut verifier, shape);
            assert_eq!(verifier.finish(), Err(TranscriptOrderError::TrailingBytes));
        }
    }

    #[test]
    fn a_wrong_nonce_fails_its_predicate() {
        let shape = Shape::new(4).expect("shape");
        let mut prover = Transcript::prover(shape, &record(1)).expect("prover");
        run(&mut prover, shape);
        let work = prover.finish().expect("complete");
        // Zero is the first candidate, so a stream of zero nonces is
        // canonical; at least one site of this shape needs another value.
        let zeros = vec![0; work_plan(shape).len()];
        assert_ne!(work, zeros, "some site searched past zero");
        let mut verifier = Transcript::verifier(shape, &record(1), &zeros).expect("verifier");
        verifier
            .absorb_proof(COMMIT_SITE, COMMITMENT_COEFFICIENTS, &[7; COMMITMENT_BYTES])
            .expect("commitment");
        let rounds = shape.rounds();
        let mut failed = false;
        for (site, count) in [
            (TAU_RANGE_SITE.to_owned(), rounds),
            (TAU_RING_SITE.to_owned(), rounds),
            (PSI_SITE.to_owned(), K),
            (TAU_HINT_SITE.to_owned(), shape.record_vars()),
            (STAGE1.gamma_site(), STAGE1.gammas),
        ] {
            match verifier.challenge_extensions(&site, count) {
                Ok(_) => {}
                Err(TranscriptOrderError::InvalidWork { .. }) => {
                    failed = true;
                    break;
                }
                Err(other) => panic!("unexpected {other:?}"),
            }
        }
        assert!(
            failed,
            "five zero nonces passed 4 + 4 + 3..=4 + 2 + 7..=8 bits"
        );
    }

    #[test]
    fn order_and_shape_are_enforced_before_the_sponge() {
        let shape = Shape::new(2).expect("shape");
        let mut transcript = Transcript::prover(shape, &record(1)).expect("prover");
        assert_eq!(
            transcript.challenge_extensions(TAU_RANGE_SITE, shape.rounds()),
            Err(TranscriptOrderError::EventOrder { index: 1 })
        );
        assert_eq!(
            transcript.absorb_proof(COMMIT_SITE, COMMITMENT_COEFFICIENTS, &[0; 8]),
            Err(TranscriptOrderError::EventShape)
        );
        assert_eq!(
            transcript.pcs_session(),
            Err(TranscriptOrderError::EventOrder { index: 1 })
        );
        assert_eq!(
            transcript.finish(),
            Err(TranscriptOrderError::Incomplete { index: 1 })
        );
    }

    #[test]
    fn non_canonical_and_oversized_nonces_are_malformed() {
        let shape = Shape::new(1).expect("shape");
        let count = work_plan(shape).len();
        // `0x80 0x00` is zero with a redundant continuation byte.
        let mut redundant = vec![0x80, 0x00];
        redundant.extend(vec![0; count - 1]);
        assert!(take_work(&mut redundant.as_slice(), shape).is_err());
        // The first site has 4 work bits, so its nonce is below 2^11.
        let mut oversized = vec![0x80, 0x10];
        oversized.extend(vec![0; count - 1]);
        assert!(take_work(&mut oversized.as_slice(), shape).is_err());
        // One nonce short.
        assert!(take_work(&mut vec![0; count - 1].as_slice(), shape).is_err());
    }
}
