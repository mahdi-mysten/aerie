//! Shape-dependent Akita verifier setup for the one digit group
//! (Section 7).
//!
//! The setup is sized from the `Fp64SignedWidth4Mldsa` row of the padded
//! record count alone: one group of `SOURCE_COUNT` polynomials, no
//! precommitted groups, one opening. The catalog holds
//! `(nv, SOURCE_COUNT)` for `nv = 13..=16`, so every batch of at most 256
//! records resolves and nothing larger does. The verifier derives the
//! public matrix from Akita's fixed seed, as the Falcon verifier does, so
//! proofs made with a producer setup verify under a standalone one.

use std::sync::Arc;

use aerie_falcon::error::{AggregationError as Error, UnsupportedBatch};
use aerie_falcon::substrate::BaseField;
use akita_config::SetupRequirements;
use akita_error::AkitaError;
use akita_params::{GroupCommitPhaseParams, OpeningScheduleSelection, ScheduleLookupKey};
use akita_serialization::Valid as _;
use akita_types::{
    derive_public_matrix_prefix, sample_akita_setup_seed, setup_seed_digest, AkitaExpandedSetup,
    AkitaSetupDescriptor, AkitaSetupSeed, AkitaVerifierSetup, SetupPrefixVerifierRegistry,
};
use akita_verifier::AkitaVerifier;

use super::{Config, Shape};

/// The catalog row and setup requirements of one shape.
pub struct Row {
    pub profile: GroupCommitPhaseParams,
    pub selection: OpeningScheduleSelection,
    pub requirements: SetupRequirements<BaseField>,
}

pub fn resolve(shape: Shape) -> Result<Row, Error> {
    let catalog = Config::catalog()?;
    let layout = shape.layout();
    let row = catalog
        .resolve_key(&ScheduleLookupKey::single(layout))
        .map_err(|_| UnsupportedBatch::Shape {
            degree: super::native::params::N,
            records: shape.records,
        })?;
    let requirements =
        SetupRequirements::from_catalog(catalog, layout.num_vars(), layout.num_polynomials())?;
    // The seed-only verifier setup below has no prefix commitments to offer.
    if !requirements.prefix_slot_ids().is_empty() {
        return Err(AkitaError::InvalidSetup(
            "the ML-DSA catalog must not require setup prefixes".to_owned(),
        )
        .into());
    }
    Ok(Row {
        profile: row.profiles().final_group,
        selection: row.selection(),
        requirements,
    })
}

/// The three digests the instance record binds, as the Falcon instance
/// does: Akita's setup seed (the commitment key), the whole schedule
/// catalog, and the catalog row this shape opens under.
pub fn identities(
    setup_seed: &AkitaSetupSeed,
    selection: OpeningScheduleSelection,
) -> Result<[[u8; 32]; 3], Error> {
    Ok([
        setup_seed_digest(setup_seed).map_err(Error::backend)?,
        Config::catalog()?.catalog_digest(),
        *selection.row_digest.as_bytes(),
    ])
}

/// The public verifier state for one live record count.
pub struct VerifierSetup {
    shape: Shape,
    profile: GroupCommitPhaseParams,
    identities: [[u8; 32]; 3],
    selection: OpeningScheduleSelection,
    pub(super) akita: AkitaVerifier<Config>,
}

impl VerifierSetup {
    /// Whether the shipped catalog has a row for this live record count.
    #[must_use]
    pub fn supports(records: usize) -> bool {
        Shape::new(records).and_then(resolve).is_ok()
    }

    /// Derive the public matrix from Akita's fixed setup seed.
    pub fn new(records: usize) -> Result<Self, Error> {
        let shape = Shape::new(records)?;
        let row = resolve(shape)?;
        let descriptor = AkitaSetupDescriptor {
            max_num_vars: row.requirements.max_num_vars(),
            max_num_batched_polys: row.requirements.max_num_batched_polys(),
            num_field_elements: row.requirements.matrix_capacity().num_field_elements,
            setup_seed: sample_akita_setup_seed(),
        };
        descriptor.check().map_err(|error| {
            AkitaError::InvalidSetup(format!("setup seed validation failed: {error}"))
        })?;
        let matrix = derive_public_matrix_prefix::<BaseField>(
            descriptor.num_field_elements,
            &descriptor.setup_seed,
        );
        let registry = SetupPrefixVerifierRegistry::new(descriptor.setup_seed.clone());
        let expanded = Arc::new(
            AkitaExpandedSetup::from_trusted_seed_derived_parts_unchecked(descriptor, matrix),
        );
        let setup = AkitaVerifierSetup::from_parts(expanded, registry)?;
        let akita = AkitaVerifier::<Config>::new(setup, Config::catalog()?.clone())?;
        Self::from_akita(shape, akita)
    }

    /// The verifier state over an Akita verifier the prover built from its
    /// own matrix.
    pub fn from_akita(shape: Shape, akita: AkitaVerifier<Config>) -> Result<Self, Error> {
        let row = resolve(shape)?;
        let identities = identities(
            &akita.setup().expanded().descriptor.setup_seed,
            row.selection,
        )?;
        Ok(Self {
            shape,
            profile: row.profile,
            identities,
            selection: row.selection,
            akita,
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

    pub(super) const fn selection(&self) -> OpeningScheduleSelection {
        self.selection
    }
}
