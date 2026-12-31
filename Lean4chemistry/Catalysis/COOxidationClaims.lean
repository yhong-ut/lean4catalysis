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

/-- Bibliographic record for the first supported-gold CO oxidation candidate.

The DOI and page range are taken from the Crossref record for the 1987
Chemistry Letters article. This record does not assert any experimental value.
-/
def haruta1987Reference : PaperReference :=
  { citationKey := "haruta1987_co_oxidation"
    title := "Novel Gold Catalysts for the Oxidation of Carbon Monoxide at a Temperature far \
      Below 0 °C"
    authors := "Masatake Haruta, Tetsuhiko Kobayashi, Hiroshi Sano, Nobumasa Yamada"
    venue := "Chemistry Letters 16(2), 405-408"
    year := 1987
    doi := some "10.1246/cl.1987.405"
    url := some "https://doi.org/10.1246/cl.1987.405" }

def attachHaruta1987Reference (claim : PaperClaim) : PaperClaim :=
  claim.withReference haruta1987Reference

def haruta1987CandidateClaims (s : State) (h : canReact s) : ClaimSet :=
  (conservationClaims s h).map attachHaruta1987Reference ++
    [attachHaruta1987Reference (reportedReactionDomainClaim s)]

def haruta1987CandidateCaseStudy
    (A Rgas T : ℝ) (s : State) (h : canReact s) : PaperCaseStudy :=
  { label := "Haruta et al. 1987 supported-gold CO oxidation candidate"
    references := [haruta1987Reference]
    assumptions := rateAssumptions A Rgas T
    measurements := []
    claims := haruta1987CandidateClaims s h
    measurementLinks := [] }

theorem haruta1987Candidate_claimReferencesComplete
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).claimReferencesComplete := by
  change ∀ claim ∈ haruta1987CandidateClaims s h, claim.reference.isSome
  intro claim hclaim
  simp only [haruta1987CandidateClaims, List.mem_append, List.mem_map,
    List.mem_singleton] at hclaim
  rcases hclaim with ⟨original, horiginal, rfl⟩ | rfl
  · rfl
  · rfl

theorem haruta1987Candidate_measurements_are_empty
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).measurements = [] := by
  rfl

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
