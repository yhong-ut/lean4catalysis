import Lean4chemistry.Catalysis.COOxidation
import Lean4chemistry.Evidence.PaperClaims
import Lean4chemistry.Evidence.PaperCaseStudy

set_option linter.style.header false

/-!
# Typed claims for the CO oxidation adapter

This module keeps the small CO oxidation model and its paper-facing claim
records together. Conservation statements carry proofs from the adapter,
while a reported mechanism statement remains explicitly unproved.
-/

namespace Lean4Chemistry.Catalysis.COOxidation

open Lean4Chemistry.Evidence.PaperClaims
open Lean4Chemistry.Evidence.PaperCaseStudies

def carbonConservationClaim (s : State) (h : canReact s) : PaperClaim :=
  { label := "surface reaction preserves carbon"
    statement := carbonAtoms (react s) = carbonAtoms s
    evidence := .proved (carbon_conserved s h)
    source := "CO oxidation adapter"
    notes := "Derived from the explicit legality condition for CO* + O* -> CO₂*."
    reference := none }

def oxygenConservationClaim (s : State) (h : canReact s) : PaperClaim :=
  { label := "surface reaction preserves oxygen"
    statement := oxygenAtoms (react s) = oxygenAtoms s
    evidence := .proved (oxygen_conserved s h)
    source := "CO oxidation adapter"
    notes := "Derived from the explicit legality condition for CO* + O* -> CO₂*."
    reference := none }

def atomInvariantClaim (s : State) (h : canReact s) : PaperClaim :=
  { label := "surface reaction preserves the atom invariant"
    statement := atomInvariant (react s) = atomInvariant s
    evidence := .proved (atomInvariant_conserved s h)
    source := "CO oxidation adapter"
    notes := "Combines the carbon and oxygen conservation theorems."
    reference := none }

def reportedReactionDomainClaim (s : State) : PaperClaim :=
  { label := "reported surface reaction domain"
    statement := canReact s
    evidence := .reported
    source := "paper-reported CO oxidation mechanism"
    notes := "The reported mechanism is retained as evidence and is not treated as a Lean proof."
    reference := none }

def conservationClaims (s : State) (h : canReact s) : ClaimSet :=
  [ carbonConservationClaim s h
  , oxygenConservationClaim s h
  , atomInvariantClaim s h ]

theorem conservationClaims_all_proved (s : State) (h : canReact s) :
    ∀ claim ∈ conservationClaims s h, claim.status = .proved := by
  intro claim hclaim
  simp only [conservationClaims, List.mem_cons] at hclaim
  rcases hclaim with rfl | rfl | rfl | hclaim
  · rfl
  · rfl
  · rfl
  · simp at hclaim

def paperCaseStudy (A Rgas T : ℝ) (s : State) (h : canReact s) : PaperCaseStudy :=
  { label := "bounded CO oxidation adapter"
    references := []
    assumptions := rateAssumptions A Rgas T
    measurements := []
    claims := conservationClaims s h ++ [reportedReactionDomainClaim s]
    measurementLinks := [] }

theorem paperCaseStudy_has_missing_reference
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    ¬ (paperCaseStudy A Rgas T s h).claimReferencesComplete := by
  intro hcomplete
  have hreported := hcomplete (reportedReactionDomainClaim s) (by
    simp [paperCaseStudy])
  simp [reportedReactionDomainClaim] at hreported

end Lean4Chemistry.Catalysis.COOxidation
