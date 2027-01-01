/-
Copyright (c) 2026 yhong-ut. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yhong-ut
-/

import Lean4catalysis.Evidence.Assumptions
import Lean4catalysis.Evidence.Characterization
import Lean4catalysis.Evidence.ComputationalEvidence
import Lean4catalysis.Evidence.Measurements
import Lean4catalysis.Evidence.PaperClaims
import Lean4catalysis.Evidence.Spectroscopy

/-!
# Paper case-study containers

A paper adapter has several evidence layers with different types. This module
provides a small container that keeps references, assumptions, dimensional
measurements, and typed claims together without asserting that the paper's
claims are true.
-/

namespace Lean4Catalysis.Evidence.PaperCaseStudies

open Lean4Catalysis.Evidence.Assumptions
open Lean4Catalysis.Evidence.Characterization
open Lean4Catalysis.Evidence.ComputationalEvidence
open Lean4Catalysis.Evidence.Measurements
open Lean4Catalysis.Evidence.PaperClaims
open Lean4Catalysis.Evidence.Spectroscopy
open Lean4Catalysis.Foundations.ChemistryTypes
open Lean4Catalysis.Foundations.Units

abbrev AnyEvidenceRecord := Σ d : Dimension, EvidenceRecord d
abbrev AnyCharacterizationRecord := CharacterizationRecord String String
abbrev AnySpectralRecord := Σ d : Dimension, SpectralRecord String String d
abbrev AnyComputationalRecord := Σ d : Dimension, ComputationalRecord d
abbrev AnyFittedParameter := Σ d : Dimension, FittedParameter d

inductive ReactionNature
  | catalytic
  | stoichiometric
  | mixed
  | undetermined
  deriving DecidableEq, Repr

inductive CatalystRole
  | catalyst
  | cocatalyst
  | promoter
  | support
  | reagent
  | none
  | undetermined
  deriving DecidableEq, Repr

inductive ControlExperimentKind
  | catalystFree
  | supportOnly
  | promoterOnly
  | substrateOnly
  | other (name : String)
  deriving DecidableEq, Repr

inductive ControlResult
  | positive
  | negative
  | inconclusive
  | unreported
  deriving DecidableEq, Repr

inductive CatalyticEvidenceStatus
  | measured
  | reported
  | inconclusive
  | unreported
  deriving DecidableEq, Repr

def CatalyticEvidenceStatus.isAvailable : CatalyticEvidenceStatus → Prop
  | .measured | .reported => True
  | .inconclusive | .unreported => False

structure CatalyticEvidence where
  turnover : CatalyticEvidenceStatus
  stability : CatalyticEvidenceStatus
  nonConsumption : CatalyticEvidenceStatus
  sourceKind : EvidenceSourceKind
  source : String
  notes : String

structure ReactionAssessment where
  reportedNature : ReactionNature
  formalNature : ReactionNature
  catalystIdentity : String
  catalystRole : CatalystRole
  catalyticEvidence : CatalyticEvidence
  sourceKind : EvidenceSourceKind
  basis : String
  source : String
  confidence : CharacterizationConfidence

structure ControlExperiment where
  kind : ControlExperimentKind
  result : ControlResult
  sourceKind : EvidenceSourceKind
  observation : String
  source : String
  notes : String

structure MechanismRecord where
  label : String
  phases : List Phase
  siteAssumptions : List String
  domain : String
  sourceKind : EvidenceSourceKind
  source : String
  notes : String

inductive EvidenceRelation
  | supports
  | reports
  | calibrates
  | contradicts
  deriving DecidableEq, Repr

structure MeasurementClaimLink where
  claim : PaperClaim
  evidence : AnyEvidenceRecord
  relation : EvidenceRelation
  notes : String

structure CharacterizationClaimLink where
  claim : PaperClaim
  evidence : AnyCharacterizationRecord
  relation : EvidenceRelation
  notes : String

structure MechanismClaimLink where
  claim : PaperClaim
  mechanism : MechanismRecord
  relation : EvidenceRelation
  notes : String

structure SpectralClaimLink where
  claim : PaperClaim
  evidence : AnySpectralRecord
  relation : EvidenceRelation
  notes : String

structure ComputationalClaimLink where
  claim : PaperClaim
  evidence : AnyComputationalRecord
  relation : EvidenceRelation
  notes : String

structure FittedParameterClaimLink where
  claim : PaperClaim
  evidence : AnyFittedParameter
  relation : EvidenceRelation
  notes : String

structure PaperCaseStudy where
  label : String
  references : List PaperReference
  assumptions : AssumptionLedger
  reactionAssessment : ReactionAssessment
  controls : List ControlExperiment
  mechanisms : List MechanismRecord
  mechanismLinks : List MechanismClaimLink
  measurements : List AnyEvidenceRecord
  characterizations : List AnyCharacterizationRecord
  spectra : List AnySpectralRecord
  computations : List AnyComputationalRecord
  fittedParameters : List AnyFittedParameter
  claims : ClaimSet
  measurementLinks : List MeasurementClaimLink
  characterizationLinks : List CharacterizationClaimLink
  spectralLinks : List SpectralClaimLink
  computationalLinks : List ComputationalClaimLink
  fittedParameterLinks : List FittedParameterClaimLink

def PaperCaseStudy.claimsByStatus
    (study : PaperCaseStudy) (status : ClaimStatus) : ClaimSet :=
  study.claims.byStatus status

def PaperCaseStudy.claimReferencesComplete (study : PaperCaseStudy) : Prop :=
  ∀ claim ∈ study.claims, claim.reference.isSome

def PaperCaseStudy.assumptionsSatisfied (study : PaperCaseStudy) : Prop :=
  AssumptionLedger.Satisfies study.assumptions

def PaperCaseStudy.assumptionSourcesRecorded (study : PaperCaseStudy) : Prop :=
  AssumptionLedger.sourcesRecorded study.assumptions

def PaperCaseStudy.controlKindRecorded
    (study : PaperCaseStudy) (kind : ControlExperimentKind) : Prop :=
  ∃ control ∈ study.controls, control.kind = kind

def PaperCaseStudy.controlsRecordKinds
    (study : PaperCaseStudy) (kinds : List ControlExperimentKind) : Prop :=
  ∀ kind ∈ kinds, study.controlKindRecorded kind

/-- The baseline controls required for the first reaction-audit pass. -/
def PaperCaseStudy.coreControlKinds : List ControlExperimentKind :=
  [.catalystFree, .supportOnly, .substrateOnly]

def PaperCaseStudy.coreControlsRecorded (study : PaperCaseStudy) : Prop :=
  study.controlsRecordKinds PaperCaseStudy.coreControlKinds

def PaperCaseStudy.controlResultRecorded
    (study : PaperCaseStudy) (kind : ControlExperimentKind)
    (result : ControlResult) : Prop :=
  ∃ control ∈ study.controls, control.kind = kind ∧ control.result = result

def PaperCaseStudy.reactionAuditRecorded (study : PaperCaseStudy) : Prop :=
  study.reactionAssessment.source ≠ "" ∧
    study.reactionAssessment.sourceKind.isKnown ∧
    study.reactionAssessment.basis ≠ "" ∧
    study.reactionAssessment.catalystIdentity ≠ "" ∧
    study.reactionAssessment.catalystRole ≠ .undetermined ∧
    study.reactionAssessment.catalyticEvidence.source ≠ "" ∧
    study.reactionAssessment.catalyticEvidence.sourceKind.isKnown ∧
    study.reactionAssessment.catalyticEvidence.notes ≠ "" ∧
    study.coreControlsRecorded

def PaperCaseStudy.controlSourcesRecorded (study : PaperCaseStudy) : Prop :=
  ∀ control ∈ study.controls,
    control.source ≠ "" ∧ control.sourceKind.isKnown

def PaperCaseStudy.controlRecordsComplete (study : PaperCaseStudy) : Prop :=
  ∀ control ∈ study.controls,
    control.observation ≠ "" ∧ control.notes ≠ ""

def PaperCaseStudy.mechanismSourcesRecorded (study : PaperCaseStudy) : Prop :=
  ∀ mechanism ∈ study.mechanisms,
    mechanism.source ≠ "" ∧ mechanism.sourceKind.isKnown

def PaperCaseStudy.mechanismRecordsComplete (study : PaperCaseStudy) : Prop :=
  ∀ mechanism ∈ study.mechanisms,
    mechanism.label ≠ "" ∧ mechanism.phases ≠ [] ∧
      mechanism.siteAssumptions ≠ [] ∧ mechanism.domain ≠ "" ∧
      mechanism.notes ≠ ""

def PaperCaseStudy.hasMechanismRecord (study : PaperCaseStudy) : Prop :=
  study.mechanisms ≠ []

/- The reaction-audit stage can be complete even when the formal catalytic
   classification remains undetermined. -/
def PaperCaseStudy.reactionAuditReady (study : PaperCaseStudy) : Prop :=
  study.reactionAuditRecorded ∧
    study.controlSourcesRecorded ∧
    study.controlRecordsComplete

def PaperCaseStudy.catalyticClassificationGate (study : PaperCaseStudy) : Prop :=
  study.reactionAuditReady ∧
    study.reactionAssessment.formalNature = .catalytic ∧
    study.reactionAssessment.catalystRole = .catalyst ∧
    study.controlResultRecorded .catalystFree .negative ∧
    study.reactionAssessment.catalyticEvidence.turnover.isAvailable ∧
    study.reactionAssessment.catalyticEvidence.nonConsumption.isAvailable

def PaperCaseStudy.measurementSourcesRecorded (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.measurements,
    record.2.source ≠ "" ∧ record.2.sourceKind.isKnown

def PaperCaseStudy.characterizationSourcesRecorded (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.characterizations,
    record.source ≠ "" ∧ record.sourceKind.isKnown

def PaperCaseStudy.characterizationRecordsComplete (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.characterizations,
    record.observation ≠ "" ∧ record.processing ≠ ""

def PaperCaseStudy.spectralSourcesRecorded (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.spectra,
    record.2.spectrum.source ≠ "" ∧
      record.2.characterization.source ≠ "" ∧
      record.2.characterization.sourceKind.isKnown

def PaperCaseStudy.spectralRecordsComplete (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.spectra,
    record.2.assignmentsHaveSamples ∧
      record.2.spectrum.processing ≠ "" ∧
      record.2.characterization.processing ≠ ""

def PaperCaseStudy.computationalSourcesRecorded (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.computations,
    record.2.evidence.source ≠ "" ∧
      record.2.evidence.sourceKind.isKnown ∧
      record.2.provenance.source ≠ ""

def PaperCaseStudy.fittedParameterSourcesRecorded (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.fittedParameters,
    record.2.evidence.source ≠ "" ∧ record.2.evidence.sourceKind.isKnown

def PaperCaseStudy.claimSourcesRecorded (study : PaperCaseStudy) : Prop :=
  ∀ claim ∈ study.claims,
    claim.source ≠ "" ∧ claim.sourceKind.isKnown

def PaperCaseStudy.linksReferenceClaims (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.measurementLinks, link.claim ∈ study.claims

def PaperCaseStudy.linksReferenceCharacterizations (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.characterizationLinks, link.claim ∈ study.claims

def PaperCaseStudy.linksReferenceMechanisms (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.mechanismLinks,
    link.claim ∈ study.claims ∧ link.mechanism ∈ study.mechanisms

def PaperCaseStudy.linksReferenceSpectra (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.spectralLinks, link.claim ∈ study.claims

def PaperCaseStudy.linksReferenceComputations (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.computationalLinks, link.claim ∈ study.claims

def PaperCaseStudy.linksReferenceFittedParameters (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.fittedParameterLinks, link.claim ∈ study.claims

def PaperCaseStudy.measurementLinksComplete (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.measurementLinks, link.notes ≠ ""

def PaperCaseStudy.characterizationLinksComplete (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.characterizationLinks, link.notes ≠ ""

def PaperCaseStudy.mechanismLinksComplete (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.mechanismLinks, link.notes ≠ ""

def PaperCaseStudy.spectralLinksComplete (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.spectralLinks, link.notes ≠ ""

def PaperCaseStudy.computationalLinksComplete (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.computationalLinks, link.notes ≠ ""

def PaperCaseStudy.fittedParameterLinksComplete (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.fittedParameterLinks, link.notes ≠ ""

def PaperCaseStudy.measurementsHaveClaimLinks (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.measurements,
    ∃ link ∈ study.measurementLinks, link.evidence = record

def PaperCaseStudy.characterizationsHaveClaimLinks (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.characterizations,
    ∃ link ∈ study.characterizationLinks, link.evidence = record

def PaperCaseStudy.mechanismsHaveClaimLinks (study : PaperCaseStudy) : Prop :=
  ∀ mechanism ∈ study.mechanisms,
    ∃ link ∈ study.mechanismLinks, link.mechanism = mechanism

def PaperCaseStudy.spectraHaveClaimLinks (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.spectra,
    ∃ link ∈ study.spectralLinks, link.evidence = record

def PaperCaseStudy.computationsHaveClaimLinks (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.computations,
    ∃ link ∈ study.computationalLinks, link.evidence = record

def PaperCaseStudy.fittedParametersHaveClaimLinks (study : PaperCaseStudy) : Prop :=
  ∀ record ∈ study.fittedParameters,
    ∃ link ∈ study.fittedParameterLinks, link.evidence = record

def PaperCaseStudy.reviewReady (study : PaperCaseStudy) : Prop :=
  study.assumptionsSatisfied ∧ study.assumptionSourcesRecorded ∧
    study.claimReferencesComplete ∧
    study.reactionAuditReady ∧ study.linksReferenceClaims ∧
    study.linksReferenceCharacterizations ∧ study.linksReferenceSpectra ∧
    study.linksReferenceMechanisms ∧
    study.linksReferenceComputations ∧ study.linksReferenceFittedParameters ∧
    study.measurementLinksComplete ∧
    study.characterizationLinksComplete ∧
    study.mechanismLinksComplete ∧
    study.spectralLinksComplete ∧
    study.computationalLinksComplete ∧
    study.fittedParameterLinksComplete ∧
    study.measurementsHaveClaimLinks ∧
    study.characterizationsHaveClaimLinks ∧
    study.mechanismsHaveClaimLinks ∧
    study.spectraHaveClaimLinks ∧
    study.computationsHaveClaimLinks ∧
    study.fittedParametersHaveClaimLinks ∧
    study.measurementSourcesRecorded ∧
    study.characterizationSourcesRecorded ∧
    study.characterizationRecordsComplete ∧
    study.hasMechanismRecord ∧
    study.mechanismSourcesRecorded ∧
    study.mechanismRecordsComplete ∧
    study.spectralSourcesRecorded ∧ study.spectralRecordsComplete ∧
    study.computationalSourcesRecorded ∧
    study.fittedParameterSourcesRecorded ∧ study.claimSourcesRecorded

theorem PaperCaseStudy.claimsByStatus_mem_iff
    (study : PaperCaseStudy) (status : ClaimStatus) (claim : PaperClaim) :
    claim ∈ study.claimsByStatus status ↔
      claim ∈ study.claims ∧ claim.status = status := by
  exact ClaimSet.mem_byStatus_iff study.claims status claim

end Lean4Catalysis.Evidence.PaperCaseStudies
