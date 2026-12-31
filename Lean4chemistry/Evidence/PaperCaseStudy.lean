import Lean4chemistry.Evidence.Assumptions
import Lean4chemistry.Evidence.Characterization
import Lean4chemistry.Evidence.Measurements
import Lean4chemistry.Evidence.PaperClaims
import Lean4chemistry.Evidence.Spectroscopy

set_option linter.style.header false

/-!
# Paper case-study containers

A paper adapter has several evidence layers with different types. This module
provides a small container that keeps references, assumptions, dimensional
measurements, and typed claims together without asserting that the paper's
claims are true.
-/

namespace Lean4Chemistry.Evidence.PaperCaseStudies

open Lean4Chemistry.Evidence.Assumptions
open Lean4Chemistry.Evidence.Characterization
open Lean4Chemistry.Evidence.Measurements
open Lean4Chemistry.Evidence.PaperClaims
open Lean4Chemistry.Evidence.Spectroscopy
open Lean4Chemistry.Foundations.Units

abbrev AnyEvidenceRecord := Σ d : Dimension, EvidenceRecord d
abbrev AnyCharacterizationRecord := CharacterizationRecord String String
abbrev AnySpectralRecord := Σ d : Dimension, SpectralRecord String String d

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

structure PaperCaseStudy where
  label : String
  references : List PaperReference
  assumptions : AssumptionLedger
  measurements : List AnyEvidenceRecord
  characterizations : List AnyCharacterizationRecord
  spectra : List AnySpectralRecord
  claims : ClaimSet
  measurementLinks : List MeasurementClaimLink

def PaperCaseStudy.claimsByStatus
    (study : PaperCaseStudy) (status : ClaimStatus) : ClaimSet :=
  study.claims.byStatus status

def PaperCaseStudy.claimReferencesComplete (study : PaperCaseStudy) : Prop :=
  ∀ claim ∈ study.claims, claim.reference.isSome

def PaperCaseStudy.assumptionsSatisfied (study : PaperCaseStudy) : Prop :=
  AssumptionLedger.Satisfies study.assumptions

def PaperCaseStudy.reviewReady (study : PaperCaseStudy) : Prop :=
  study.assumptionsSatisfied ∧ study.claimReferencesComplete

def PaperCaseStudy.linksReferenceClaims (study : PaperCaseStudy) : Prop :=
  ∀ link ∈ study.measurementLinks, link.claim ∈ study.claims

theorem PaperCaseStudy.claimsByStatus_mem_iff
    (study : PaperCaseStudy) (status : ClaimStatus) (claim : PaperClaim) :
    claim ∈ study.claimsByStatus status ↔
      claim ∈ study.claims ∧ claim.status = status := by
  exact ClaimSet.mem_byStatus_iff study.claims status claim

end Lean4Chemistry.Evidence.PaperCaseStudies
