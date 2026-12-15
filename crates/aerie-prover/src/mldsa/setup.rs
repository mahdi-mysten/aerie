//! Shape-dependent Akita prover setup for the one digit group (Section 7).
//!
//! The row, the setup requirements and the instance identities are the
//! verifier crate's (`aerie_mldsa`'s `setup`); this half provisions the
//! public matrix and the commitment backend over them.

use std::sync::Arc;

use akita_params::{GroupCommitPhaseParams, ScheduleLookupKey};
use akita_pcs::{
    new_prover_setup, AkitaCommitmentScheme, AkitaProverSetup, CpuBackend, DensePoly, GroupContext,
};
use jolt_field::Zero as _;

use super::shared::internals::setup::{identities, resolve};
use super::{Config, Shape, VerifierSetup, SOURCE_COUNT};
use crate::error::AggregationError as Error;
use crate::protocol::zero_extension::pcs_length;
use crate::substrate::{BaseField, OpeningField};

/// Reusable prover state for one live record count.
pub struct ProverSetup {
    shape: Shape,
    profile: GroupCommitPhaseParams,
    identities: [[u8; 32]; 3],
    pub(super) prover: AkitaProverSetup<BaseField>,
    pub(super) backend: CpuBackend<BaseField, OpeningField>,
}

impl ProverSetup {
    /// Whether the shipped catalog has a row for this live record count:
    /// `1 <= records <= 256`.
    #[must_use]
    pub fn supports(records: usize) -> bool {
        Shape::new(records).and_then(resolve).is_ok()
    }

    /// Provision the public matrix, warm the backend for the row's schedule
    /// and the compression caches with one zero commit, as the Falcon
    /// producer setup does so the first timed commit is representative.
    pub fn new(records: usize) -> Result<Self, Error> {
        let shape = Shape::new(records)?;
        let row = resolve(shape)?;
        let catalog = Config::catalog()?;
        let prover = new_prover_setup(&row.requirements)?;
        let backend = CpuBackend::new(Arc::clone(&prover.expanded))?;
        let schedule = catalog
            .resolve_key(&ScheduleLookupKey::single(shape.layout()))?
            .schedule();
        backend.prewarm(schedule)?;
        let physical = pcs_length(shape.cells());
        let zero = DensePoly::from_field_evals(
            physical.trailing_zeros() as usize,
            vec![BaseField::zero(); physical],
        )?;
        let source = backend.import_source(vec![zero; SOURCE_COUNT])?;
        backend.commit(
            catalog,
            &source,
            GroupContext::scheduler_without_precommitted_groups(),
        )?;
        let identities = identities(&prover.expanded.descriptor.setup_seed, row.selection)?;
        Ok(Self {
            shape,
            profile: row.profile,
            identities,
            prover,
            backend,
        })
    }

    #[must_use]
    pub const fn shape(&self) -> Shape {
        self.shape
    }

    #[must_use]
    pub const fn records(&self) -> usize {
        self.shape.records
    }

    pub(super) const fn profile(&self) -> &GroupCommitPhaseParams {
        &self.profile
    }

    /// Setup-seed, catalog and catalog-row digests of the instance record.
    pub(super) const fn identities(&self) -> &[[u8; 32]; 3] {
        &self.identities
    }

    /// The verifier over this setup's own matrix.
    pub fn verifier(&self) -> Result<VerifierSetup, Error> {
        let scheme = AkitaCommitmentScheme::<Config>::new(Config::catalog()?.clone());
        let akita = scheme.verifier(scheme.setup_verifier(&self.prover)?)?;
        VerifierSetup::from_akita(self.shape, akita)
    }
}
