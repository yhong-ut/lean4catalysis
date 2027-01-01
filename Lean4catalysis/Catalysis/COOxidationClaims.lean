/-
Copyright (c) 2026 yhong-ut. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yhong-ut
-/

import Lean4catalysis.Catalysis.COOxidation
import Lean4catalysis.Evidence.Characterization
import Lean4catalysis.Evidence.PaperClaims
import Lean4catalysis.Evidence.PaperCaseStudy

/-!
# Typed claims for the CO oxidation adapter

This module keeps the small CO oxidation model and its paper-facing claim
records together. Conservation statements carry proofs from the adapter,
while a reported mechanism statement remains explicitly unproved.
-/

namespace Lean4Catalysis.Catalysis.COOxidation

open Lean4Catalysis.Catalysis.ElementarySteps
open Lean4Catalysis.Evidence.Characterization
open Lean4Catalysis.Evidence.Measurements
open Lean4Catalysis.Evidence.PaperClaims
open Lean4Catalysis.Evidence.PaperCaseStudies
open Lean4Catalysis.Foundations.Units

def carbonConservationClaim (s : State) (h : canReact s) : PaperClaim :=
  { label := "surface reaction preserves carbon"
    statement := carbonAtoms (react s) = carbonAtoms s
    evidence := .proved (carbon_conserved s h)
    sourceKind := .derived
    source := "CO oxidation adapter"
    notes := "Derived from the explicit legality condition for CO* + O* -> CO₂*."
    reference := none }

def oxygenConservationClaim (s : State) (h : canReact s) : PaperClaim :=
  { label := "surface reaction preserves oxygen"
    statement := oxygenAtoms (react s) = oxygenAtoms s
    evidence := .proved (oxygen_conserved s h)
    sourceKind := .derived
    source := "CO oxidation adapter"
    notes := "Derived from the explicit legality condition for CO* + O* -> CO₂*."
    reference := none }

def atomInvariantClaim (s : State) (h : canReact s) : PaperClaim :=
  { label := "surface reaction preserves the atom invariant"
    statement := atomInvariant (react s) = atomInvariant s
    evidence := .proved (atomInvariant_conserved s h)
    sourceKind := .derived
    source := "CO oxidation adapter"
    notes := "Combines the carbon and oxygen conservation theorems."
    reference := none }

def reportedReactionDomainClaim (s : State) : PaperClaim :=
  { label := "reported surface reaction domain"
    statement := canReact s
    evidence := .reported
    sourceKind := .paper
    source := "paper-reported CO oxidation mechanism"
    notes := "The reported mechanism is retained as evidence and is not treated as a Lean proof."
    reference := none }

def conservationClaims (s : State) (h : canReact s) : ClaimSet :=
  [ carbonConservationClaim s h
  , oxygenConservationClaim s h
  , atomInvariantClaim s h ]

def boundedMechanismRestorationClaim (s : State) (h : canReact s) : PaperClaim :=
  { label := "bounded reversible surface path restores the state"
    statement := runInvariant boundedSurfaceMechanism s = s
    evidence := .proved (boundedSurfaceMechanism_restores_state s h)
    sourceKind := .derived
    source := "CO oxidation bounded surface mechanism"
    notes := "The forward and reverse surface steps restore the adapter state. \
      This is a model-derived result and is not evidence of a complete paper cycle."
    reference := none }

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

def haruta1987LowTemperature : Temperature :=
  kelvin.measure 203.15

def haruta1987TemperatureMeasurement : AnyEvidenceRecord :=
  ⟨temperatureDim,
    exactEvidenceWithSourceKind haruta1987LowTemperature .experimental .paper
      "Haruta et al. 1987 abstract, DOI 10.1246/cl.1987.405"
      "The abstract reports CO oxidation at temperatures as low as -70 °C. \
      The reported point is converted to 203.15 K. The exact interval records the \
      reported point, not an uncertainty estimate."⟩

def haruta1987PreparationCharacterization : AnyCharacterizationRecord :=
  { method := .other "coprecipitation and catalyst composition"
    target := .phase .bulkSolid
    kind := .experimental
    sourceKind := .paper
    status := .observation
    confidence := .medium
    observation := "The abstract reports coprecipitated ultra-fine gold particles with \
      oxides of Fe, Co, or Ni."
    source := "Haruta et al. 1987 abstract, DOI 10.1246/cl.1987.405"
    processing := "Manual transcription from the abstract. The full PDF and \
      particle-size values were not reviewed." }

def haruta1987PreparationClaim : PaperClaim :=
  { label := "reported ultra-fine gold catalyst preparation"
    statement := haruta1987PreparationCharacterization.observation ≠ ""
    evidence := .reported
    sourceKind := .paper
    source := "Haruta et al. 1987 abstract, DOI 10.1246/cl.1987.405"
    notes := "The abstract reports coprecipitated ultra-fine gold particles with \
      oxides of Fe, Co, or Ni. The observation remains a paper-reported claim."
    reference := none }

def haruta1987ReactionAssessment : ReactionAssessment :=
  { reportedNature := .catalytic
    formalNature := .undetermined
    catalystIdentity := "ultra-fine gold particles with oxides of Fe, Co, or Ni"
    catalystRole := .catalyst
    catalyticEvidence :=
      { turnover := .unreported
        stability := .reported
        nonConsumption := .unreported
        sourceKind := .paper
        source := "Haruta et al. 1987 abstract, DOI 10.1246/cl.1987.405"
        notes := "The abstract reports stability in a moistened gas atmosphere, but does not \
          establish turnover or non-consumption." }
    sourceKind := .paper
    basis := "The abstract calls the materials gold catalysts, but catalyst-free and \
      support-only controls were not available."
    source := "Haruta et al. 1987 abstract, DOI 10.1246/cl.1987.405"
    confidence := .medium }

def haruta1987CatalystFreeControl : ControlExperiment :=
  { kind := .catalystFree
    result := .unreported
    sourceKind := .paper
    observation := "The accessible abstract does not report a catalyst-free blank experiment."
    source := "Haruta et al. 1987 abstract, DOI 10.1246/cl.1987.405"
    notes := "The full paper must be checked before formally classifying the reaction as \
      catalytic." }

def haruta1987SupportOnlyControl : ControlExperiment :=
  { kind := .supportOnly
    result := .unreported
    sourceKind := .paper
    observation := "The accessible abstract does not report a support-only control."
    source := "Haruta et al. 1987 abstract, DOI 10.1246/cl.1987.405"
    notes := "No support-only result is inferred from the catalyst composition statement." }

def haruta1987SubstrateOnlyControl : ControlExperiment :=
  { kind := .substrateOnly
    result := .unreported
    sourceKind := .paper
    observation := "The accessible abstract does not report a substrate-only control."
    source := "Haruta et al. 1987 abstract, DOI 10.1246/cl.1987.405"
    notes := "The full paper must be checked for the feed-only experiment." }

def haruta1987BoundedMechanism : MechanismRecord :=
  { label := "bounded surface CO oxidation adapter"
    phases := [.surface]
    siteAssumptions :=
      [ "CO* and O* are represented by nonnegative surface counts"
      , "CO₂* is represented as a surface product count"
      , "the adapter does not model gas-phase exchange or site geometry" ]
    domain := "CO* + O* ↔ CO₂*"
    sourceKind := .derived
    source := "CO oxidation adapter"
    notes := "This is a bounded formal adapter for the paper candidate, not a \
      complete transcription of the Haruta mechanism." }

def haruta1987MechanismClaimLink (s : State) : MechanismClaimLink :=
  { claim := attachHaruta1987Reference (reportedReactionDomainClaim s)
    mechanism := haruta1987BoundedMechanism
    relation := .supports
    notes := "The bounded adapter is linked to the paper-reported CO oxidation \
      domain, while its omitted gas exchange and site geometry remain explicit." }

def haruta1987Controls : List ControlExperiment :=
  [ haruta1987CatalystFreeControl
  , haruta1987SupportOnlyControl
  , haruta1987SubstrateOnlyControl ]

def haruta1987CandidateClaims (s : State) (h : canReact s) : ClaimSet :=
  (conservationClaims s h).map attachHaruta1987Reference ++
    [ attachHaruta1987Reference (reportedReactionDomainClaim s)
    , attachHaruta1987Reference haruta1987PreparationClaim
    , attachHaruta1987Reference (boundedMechanismRestorationClaim s h) ]

def haruta1987CandidateCaseStudy
    (A Rgas T : ℝ) (s : State) (h : canReact s) : PaperCaseStudy :=
  { label := "Haruta et al. 1987 supported-gold CO oxidation candidate"
    references := [haruta1987Reference]
    assumptions := rateAssumptions A Rgas T
    reactionAssessment := haruta1987ReactionAssessment
    controls := haruta1987Controls
    mechanisms := [haruta1987BoundedMechanism]
    mechanismLinks := [haruta1987MechanismClaimLink s]
    measurements := [haruta1987TemperatureMeasurement]
    characterizations := [haruta1987PreparationCharacterization]
    spectra := []
    computations := []
    fittedParameters := []
    claims := haruta1987CandidateClaims s h
    measurementLinks :=
      [{ claim := attachHaruta1987Reference (reportedReactionDomainClaim s)
         evidence := haruta1987TemperatureMeasurement
         relation := .reports
         notes := "The abstract-level low-temperature record is linked to the \
           reported CO oxidation domain." }]
    characterizationLinks :=
      [{ claim := attachHaruta1987Reference haruta1987PreparationClaim
         evidence := haruta1987PreparationCharacterization
         relation := .reports
         notes := "The abstract-level preparation observation is linked to its \
           reported characterization claim." }]
    spectralLinks := []
    computationalLinks := []
    fittedParameterLinks := [] }

theorem haruta1987Candidate_claimReferencesComplete
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).claimReferencesComplete := by
  change ∀ claim ∈ haruta1987CandidateClaims s h, claim.reference.isSome
  intro claim hclaim
  simp only [haruta1987CandidateClaims, List.mem_append, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hclaim
  rcases hclaim with ⟨original, horiginal, rfl⟩ | hclaim
  · rfl
  · rcases hclaim with rfl | rfl | rfl
    · rfl
    · rfl
    · rfl

theorem haruta1987Candidate_measurements_include_low_temperature
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).measurements =
      [haruta1987TemperatureMeasurement] := by
  rfl

theorem haruta1987Candidate_links_reference_claims
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).linksReferenceClaims := by
  intro link hlink
  simp only [haruta1987CandidateCaseStudy, List.mem_singleton] at hlink ⊢
  subst link
  simp [haruta1987CandidateClaims]

theorem haruta1987Candidate_links_reference_characterizations
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).linksReferenceCharacterizations := by
  intro link hlink
  simp only [haruta1987CandidateCaseStudy, List.mem_singleton] at hlink
  subst link
  simp [haruta1987CandidateCaseStudy, haruta1987CandidateClaims]

theorem haruta1987Candidate_links_reference_mechanisms
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).linksReferenceMechanisms := by
  intro link hlink
  simp only [haruta1987CandidateCaseStudy, List.mem_singleton] at hlink ⊢
  subst link
  constructor
  · simp [haruta1987MechanismClaimLink, haruta1987CandidateClaims]
  · rfl

theorem haruta1987Candidate_mechanism_links_cover_records
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).mechanismsHaveClaimLinks := by
  intro mechanism hmechanism
  have hmechanism' : mechanism = haruta1987BoundedMechanism := by
    simpa only [haruta1987CandidateCaseStudy, List.mem_singleton] using hmechanism
  subst mechanism
  simp only [haruta1987CandidateCaseStudy, List.mem_singleton]
  exact ⟨haruta1987MechanismClaimLink s, rfl, rfl⟩

theorem haruta1987Candidate_measurement_links_cover_records
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).measurementsHaveClaimLinks := by
  intro record hrecord
  have hrecord' : record = haruta1987TemperatureMeasurement := by
    simpa only [haruta1987CandidateCaseStudy, List.mem_singleton] using hrecord
  subst record
  simp only [haruta1987CandidateCaseStudy, List.mem_singleton]
  exact ⟨
    { claim := attachHaruta1987Reference (reportedReactionDomainClaim s)
      evidence := haruta1987TemperatureMeasurement
      relation := .reports
      notes := "The abstract-level low-temperature record is linked to the \
        reported CO oxidation domain." },
    rfl, rfl⟩

theorem haruta1987Candidate_characterization_links_cover_records
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).characterizationsHaveClaimLinks := by
  intro record hrecord
  have hrecord' : record = haruta1987PreparationCharacterization := by
    simpa only [haruta1987CandidateCaseStudy, List.mem_singleton] using hrecord
  subst record
  simp only [haruta1987CandidateCaseStudy, List.mem_singleton]
  exact ⟨
    { claim := attachHaruta1987Reference haruta1987PreparationClaim
      evidence := haruta1987PreparationCharacterization
      relation := .reports
      notes := "The abstract-level preparation observation is linked to its \
        reported characterization claim." },
    rfl, rfl⟩

theorem haruta1987Candidate_records_catalyst_free_control
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).controlKindRecorded .catalystFree := by
  exact ⟨haruta1987CatalystFreeControl, by
    simp [haruta1987CandidateCaseStudy, haruta1987Controls], rfl⟩

theorem haruta1987Candidate_records_support_only_control
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).controlKindRecorded .supportOnly := by
  exact ⟨haruta1987SupportOnlyControl, by
    simp [haruta1987CandidateCaseStudy, haruta1987Controls], rfl⟩

theorem haruta1987Candidate_catalytic_gate_not_passed
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    ¬ (haruta1987CandidateCaseStudy A Rgas T s h).catalyticClassificationGate := by
  intro hgate
  have hformal := hgate.2.1
  simp [haruta1987CandidateCaseStudy, haruta1987ReactionAssessment] at hformal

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
    reactionAssessment :=
      { reportedNature := .undetermined
        formalNature := .undetermined
        catalystIdentity := "not supplied by the generic adapter"
        catalystRole := .undetermined
        catalyticEvidence :=
          { turnover := .unreported
            stability := .unreported
            nonConsumption := .unreported
            sourceKind := .derived
            source := "CO oxidation adapter"
            notes := "No paper-specific turnover, stability, or non-consumption evidence \
              is supplied." }
        sourceKind := .derived
        basis := "The generic adapter has no paper-specific catalyst or control records."
        source := "CO oxidation adapter"
        confidence := .unreported }
    controls := []
    mechanisms := []
    mechanismLinks := []
    measurements := []
    characterizations := []
    spectra := []
    computations := []
    fittedParameters := []
    claims := conservationClaims s h ++ [reportedReactionDomainClaim s]
    measurementLinks := []
    characterizationLinks := []
    spectralLinks := []
    computationalLinks := []
    fittedParameterLinks := [] }

theorem paperCaseStudy_has_missing_reference
    (A Rgas T : ℝ) (s : State) (h : canReact s) :
    ¬ (paperCaseStudy A Rgas T s h).claimReferencesComplete := by
  intro hcomplete
  have hreported := hcomplete (reportedReactionDomainClaim s) (by
    simp [paperCaseStudy])
  simp [reportedReactionDomainClaim] at hreported

end Lean4Catalysis.Catalysis.COOxidation
