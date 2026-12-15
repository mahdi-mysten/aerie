//! The one Akita commitment of the 160 digit tables.

use akita_pcs::{CommitmentHandle, DensePoly, GroupContext};
use akita_types::CommittedGroup;

use super::setup::ProverSetup;
use super::Config;
use crate::error::AggregationError as Error;
use crate::substrate::{BaseField, OpeningField};

/// The committed group: its transcript payload, the self-describing
/// group the opening claims name, and the backend handle the opening reuses.
pub(super) struct Commitment {
    pub payload: Vec<u8>,
    pub group: CommittedGroup<BaseField>,
    pub handle: CommitmentHandle<BaseField, OpeningField>,
}

/// Commit the polynomials as the scalar row of the ML-DSA catalog. There are
/// no precommitted groups, so the scheduler context is the plain one.
pub(super) fn commit(
    setup: &ProverSetup,
    polynomials: Vec<DensePoly<BaseField>>,
) -> Result<Commitment, Error> {
    let source = setup.backend.import_source(polynomials)?;
    let output = setup.backend.commit(
        Config::catalog()?,
        &source,
        GroupContext::scheduler_without_precommitted_groups(),
    )?;
    // The verifier rebuilds the group from the catalog profile alone, so a
    // commit under any other profile could never be opened against it.
    if output.committed_group.profile() != setup.profile() {
        return Err(Error::internal(
            "the committed digit group differs from its catalog profile",
        ));
    }
    let payload =
        aerie_falcon::protocol::pcs::serialized_commitment(output.committed_group.commitment())?;
    Ok(Commitment {
        payload,
        group: output.committed_group,
        handle: output.private_handle,
    })
}
