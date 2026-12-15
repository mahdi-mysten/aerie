//! The 160 committed digit tables of Section 3 as the kernels, the
//! commitment and the stage-three relations consume them.
//!
//! The native crate lays the batch out (`digit_tables`); this module wraps
//! the result once as validated [`CodedSource`]s, whose pair codes the three
//! Falcon kernels read, once as zero-extended Akita polynomials, and once as
//! the recombined family values (3.1) the relation instances fold. Padded
//! records carry the digits of the padded witness, so every row decodes
//! under the same affine offset and no live-row selector is needed.

use super::native::{
    digits::{digit_tables, Family, DIGIT_MAX, DIGIT_MIN, SOURCE_COUNT},
    Witness,
};
use akita_pcs::DensePoly;
use jolt_field::{Ring as _, Zero as _};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

use super::Shape;
use crate::error::AggregationError as Error;
use crate::protocol::source_tables::CodedSource;
use crate::protocol::zero_extension::pcs_length;
use crate::substrate::{BaseField, OpeningField as E};

/// The digit tables of one batch over the shared domain.
pub(super) struct DigitTables {
    shape: Shape,
    tables: Vec<Vec<i8>>,
    /// Whether a test edited a table after the witnesses were checked; the
    /// prover's own consistency assertions presume an honest batch.
    #[cfg(test)]
    edited: bool,
}

impl DigitTables {
    /// Lay `witnesses` into the 160 tables; the cells past the live records
    /// hold the padded witness.
    pub(super) fn build(shape: Shape, witnesses: &[Witness]) -> Result<Self, Error> {
        if witnesses.len() != shape.records {
            return Err(Error::internal(
                "digit tables need one witness per live record",
            ));
        }
        let tables = digit_tables(witnesses);
        debug_assert_eq!(tables.len(), SOURCE_COUNT);
        debug_assert!(tables.iter().all(|table| table.len() == shape.cells()));
        Ok(Self {
            shape,
            tables,
            #[cfg(test)]
            edited: false,
        })
    }

    /// Validate every table against the width-4 alphabet and encode the pair
    /// codes the kernels index by. Every family shares the alphabet
    /// `[-8, 7]`; the windows differ only in digit count and offset.
    pub(super) fn coded(&self) -> Result<Vec<CodedSource<'_>>, Error> {
        fn code(table: &[i8]) -> Result<CodedSource<'_>, Error> {
            Ok(CodedSource::new(table, DIGIT_MIN, DIGIT_MAX)?)
        }
        #[cfg(feature = "parallel")]
        {
            self.tables.par_iter().map(|table| code(table)).collect()
        }
        #[cfg(not(feature = "parallel"))]
        {
            self.tables.iter().map(|table| code(table)).collect()
        }
    }

    /// One Akita source polynomial per table, zero-extended to the catalog
    /// floor exactly as the Falcon groups are.
    pub(super) fn polynomials(&self) -> Result<Vec<DensePoly<BaseField>>, Error> {
        let physical = pcs_length(self.shape.cells());
        let num_vars = physical.trailing_zeros() as usize;
        let lift = |table: &Vec<i8>| -> Result<DensePoly<BaseField>, Error> {
            let mut evaluations = Vec::with_capacity(physical);
            evaluations.extend(
                table
                    .iter()
                    .map(|&digit| BaseField::from_i64(i64::from(digit))),
            );
            evaluations.resize(physical, BaseField::zero());
            Ok(DensePoly::from_field_evals(num_vars, evaluations)?)
        };
        #[cfg(feature = "parallel")]
        {
            self.tables.par_iter().map(lift).collect()
        }
        #[cfg(not(feature = "parallel"))]
        {
            self.tables.iter().map(lift).collect()
        }
    }

    /// Ring element `poly` of `family` at every cell by the affine
    /// recombination (3.1), `sum_s 16^s a_s + C`, lifted to the opening
    /// field. On a Boolean point this is the multilinear extension the
    /// verifier recombines from the opened digits, so the relations may fold
    /// it in place of the digits.
    fn recombined(&self, family: Family, poly: usize) -> Vec<E> {
        let first = family.first_source() + poly * family.digits();
        let digits = &self.tables[first..first + family.digits()];
        let offset = i64::from(family.offset());
        (0..self.shape.cells())
            .map(|cell| {
                let value = digits
                    .iter()
                    .rev()
                    .fold(0_i64, |acc, table| acc * 16 + i64::from(table[cell]));
                E::from_i64(value + offset)
            })
            .collect()
    }

    /// The recombined values of every ring element of `family`.
    pub(super) fn family_values(&self, family: Family) -> Vec<Vec<E>> {
        let poly = |poly: usize| self.recombined(family, poly);
        #[cfg(feature = "parallel")]
        {
            (0..family.polys()).into_par_iter().map(poly).collect()
        }
        #[cfg(not(feature = "parallel"))]
        {
            (0..family.polys()).map(poly).collect()
        }
    }

    /// One digit table lifted as it is: the `Sigma` digits enter (4.4) raw.
    pub(super) fn lifted(&self, source: usize) -> Vec<E> {
        self.tables[source]
            .iter()
            .map(|&digit| E::from_i64(i64::from(digit)))
            .collect()
    }

    /// Whether every table still holds the checked witnesses.
    #[cfg(test)]
    pub(super) const fn is_honest(&self) -> bool {
        !self.edited
    }

    /// Adversarial hook: the tables stay as built, but the prover is about
    /// to speak for a statement they do not satisfy, so its own consistency
    /// assertions no longer apply.
    #[cfg(test)]
    pub(super) const fn mark_edited(&mut self) {
        self.edited = true;
    }

    /// Adversarial hook: edit one committed digit before anything is derived
    /// from the tables. The prover then runs honestly on the edited table,
    /// relation tables included.
    #[cfg(test)]
    pub(super) fn table_mut(&mut self, source: usize) -> &mut [i8] {
        self.edited = true;
        &mut self.tables[source]
    }
}
