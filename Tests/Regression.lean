/-
Copyright (c) 2026 yhong-ut. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yhong-ut
-/

import Lean4catalysis

/-!
# Regression checks

These examples keep the public interfaces used by the roadmap's surface-model
and paper-adapter layers typechecked together.
-/

namespace Lean4CatalysisTests

open Lean4Catalysis.Catalysis.COOxidation
open Lean4Catalysis.Catalysis.Adsorption
open Lean4Catalysis.Catalysis.Defects
open Lean4Catalysis.Catalysis.ElementarySteps
open Lean4Catalysis.Catalysis.GraphDefects
open Lean4Catalysis.Catalysis.GraphSpillover
open Lean4Catalysis.Catalysis.MultiOccupancy
open Lean4Catalysis.Catalysis.PhaseState
open Lean4Catalysis.Catalysis.SurfaceGraph
open Lean4Catalysis.Catalysis.SurfaceOccupancy
open Lean4Catalysis.Foundations.Graphs
open Lean4Catalysis.Foundations.MolecularStructures
open Lean4Catalysis.Foundations.ReactionNetworks
open Lean4Catalysis.Foundations.Stoichiometry
open Lean4Catalysis.Foundations.Units
open Lean4Catalysis.Evidence.Assumptions
open Lean4Catalysis.Evidence.Characterization
open Lean4Catalysis.Evidence.ComputationalEvidence
open Lean4Catalysis.Evidence.Measurements
open Lean4Catalysis.Evidence.PaperCaseStudies
open Lean4Catalysis.Evidence.PaperClaims
open Lean4Catalysis.Evidence.Spectroscopy
open Lean4Catalysis.PhysicalChemistry.Microkinetics
open Lean4Catalysis.PhysicalChemistry.RateEquations

variable {V T A : Type} [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A]

example (h : Occupancy (Fin 2)) (hpos : 0 < h 0) :
    total (move h 0 1) = total h := by
  exact move_total h 0 1 (by decide) hpos

example (G : SiteGraph V T) (w u v : V)
    (huw : u ≠ w) (hvw : v ≠ w) :
    (withVacancy G w).edge u v = G.edge u v := by
  exact vacancy_far_edge_unchanged G w u v huw hvw

example (N p : ℕ) (hp : 0 < p) (i j : Fin N) :
    Adjacent (chainGraph N p hp) i j ↔ isNeighbor N i j := by
  exact chainGraph_adjacent_iff hp i j

example (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) (path : List (V × V))
    (hb : Bounded capacity h)
    (hvalid : ValidGraphPath G capacity h path) :
    Bounded capacity (runGraphPath G capacity h path) := by
  exact runGraphPath_bounded G capacity h path hb hvalid

example (s : State) (h : canReact s) :
    atomInvariant (react s) = atomInvariant s := by
  exact atomInvariant_conserved s h

example (s : State) (h : canReact s) :
    (boundedMechanismRestorationClaim s h).status = .proved := by
  rfl

example (s : State) (h : canReact s) :
    attachHaruta1987Reference (boundedMechanismRestorationClaim s h) ∈
      haruta1987CandidateClaims s h := by
  simp [haruta1987CandidateClaims]

example (s : State) (h : canReact s) :
    ValidInvariantPath s boundedSurfaceMechanism := by
  exact boundedSurfaceMechanism_valid s h

example (s : State) (h : canReact s) :
    atomInvariant (runInvariant boundedSurfaceMechanism s) = atomInvariant s := by
  exact boundedSurfaceMechanism_preserves_atomInvariant s h

example (s : State) (h : canReact s) :
    runInvariant boundedSurfaceMechanism s = s := by
  exact boundedSurfaceMechanism_restores_state s h

example (capacity : ℕ) (s : State) (hcapacity : capacityBound capacity s)
    (h : canReact s) :
    capacityBound capacity (runInvariant boundedSurfaceMechanism s) := by
  exact boundedSurfaceMechanism_capacity_preserved capacity s hcapacity h

example (capacity : ℕ) (s : State) (hcapacity : capacityBound capacity s)
    (h : canReact s) :
    capacityBound capacity (react s) := by
  exact react_capacity_preserved capacity s hcapacity h

example (capacity : ℕ) (s : State)
    (h : canReverseWithCapacity capacity s) :
    capacityBound capacity (reverse s) := by
  exact reverse_capacity_preserved capacity s h

example (s : Lean4Catalysis.Catalysis.COPhaseAdapter.State)
    (h : Lean4Catalysis.Catalysis.COPhaseAdapter.canAdsorbCO s) :
    totalMaterial (Lean4Catalysis.Catalysis.COPhaseAdapter.adsorbCO s) =
      totalMaterial s := by
  exact Lean4Catalysis.Catalysis.COPhaseAdapter.adsorbCO_conserves s h

example (s : Lean4Catalysis.Catalysis.COPhaseAdapter.State)
    (h : Lean4Catalysis.Catalysis.COPhaseAdapter.canAdsorbCO s) :
    siteLoad (Lean4Catalysis.Catalysis.COPhaseAdapter.adsorbCO s).surface
        Lean4Catalysis.Catalysis.COPhaseAdapter.coSite ≤
      s.capacity Lean4Catalysis.Catalysis.COPhaseAdapter.coSite := by
  exact Lean4Catalysis.Catalysis.COPhaseAdapter.adsorbCO_site_capacity s h

example (s : Lean4Catalysis.Catalysis.COPhaseAdapter.State)
    (h : Lean4Catalysis.Catalysis.COPhaseAdapter.canDesorbCO s) :
    totalMaterial (Lean4Catalysis.Catalysis.COPhaseAdapter.desorbCO s) =
      totalMaterial s := by
  exact Lean4Catalysis.Catalysis.COPhaseAdapter.desorbCO_conserves s h

example (s : Lean4Catalysis.Catalysis.COPhaseAdapter.State)
    (h : Lean4Catalysis.Catalysis.COPhaseAdapter.canOxidizeCO s) :
    Lean4Catalysis.Catalysis.COPhaseAdapter.toCOState
        (Lean4Catalysis.Catalysis.COPhaseAdapter.oxidizeCO s) =
      Lean4Catalysis.Catalysis.COOxidation.react
        (Lean4Catalysis.Catalysis.COPhaseAdapter.toCOState s) := by
  exact Lean4Catalysis.Catalysis.COPhaseAdapter.oxidizeCO_toCOState s h

example (s : Lean4Catalysis.Catalysis.COPhaseAdapter.State)
    (h : Lean4Catalysis.Catalysis.COPhaseAdapter.canOxidizeCO s) :
    Lean4Catalysis.Catalysis.COPhaseAdapter.phaseAtomInvariant
        (Lean4Catalysis.Catalysis.COPhaseAdapter.oxidizeCO s) =
      Lean4Catalysis.Catalysis.COPhaseAdapter.phaseAtomInvariant s := by
  exact Lean4Catalysis.Catalysis.COPhaseAdapter.oxidizeCO_atomInvariant_conserved s h

example (s : Lean4Catalysis.Catalysis.COPhaseAdapter.State)
    (h : Lean4Catalysis.Catalysis.COPhaseAdapter.canOxidizeCO s) :
    totalSpecies
          (Lean4Catalysis.Catalysis.COPhaseAdapter.oxidizeCO s).surface + 1 =
      totalSpecies s.surface := by
  exact Lean4Catalysis.Catalysis.COPhaseAdapter.oxidizeCO_occupied_decreases s h

example {T : Type} (G : SiteGraph V T)
    (s : Lean4Catalysis.Catalysis.COPhaseAdapter.GraphState V)
    (u v : V)
    (h : Lean4Catalysis.Catalysis.COPhaseAdapter.canDiffuseCO G s u v) :
    totalMaterial
        (Lean4Catalysis.Catalysis.COPhaseAdapter.diffuseCO s u v) =
      totalMaterial s := by
  exact Lean4Catalysis.Catalysis.COPhaseAdapter.diffuseCO_conserves G s u v h

example {T : Type} (G : SiteGraph V T)
    (s : Lean4Catalysis.Catalysis.COPhaseAdapter.GraphState V)
    (u v : V) (hbounded : SiteBounded s.capacity s.surface)
    (h : Lean4Catalysis.Catalysis.COPhaseAdapter.canDiffuseCO G s u v) :
    SiteBounded s.capacity
      (Lean4Catalysis.Catalysis.COPhaseAdapter.diffuseCO s u v).surface := by
  exact Lean4Catalysis.Catalysis.COPhaseAdapter.diffuseCO_preserves_capacity
    G s u v hbounded h

example (x : ℝ) :
    Unit.convert nanometer meter x = x / 1_000_000_000 := by
  exact nanometer_to_meter x

example (x : ℝ) :
    Unit.convert meter meter x = x := by
  exact Unit.convert_same meter x

example : ElementSymbol.atomicNumber .Pt = 78 := by
  rfl

example : ElementSymbol.symbol .Og = "Og" := by
  rfl

example : ElementSymbol.toElement .O = Element.oxygen := by
  rfl

example : Element.hydrogen.typicalValence? = some 1 := by
  exact Element.hydrogen_typicalValence

example : Element.carbon.typicalValence? = some 4 := by
  exact Element.carbon_typicalValence

example : Element.oxygen.typicalValence? = some 2 := by
  exact Element.oxygen_typicalValence

example (e : Element) (h : e.atomicNumber ≠ 1)
    (h6 : e.atomicNumber ≠ 6) (h8 : e.atomicNumber ≠ 8) :
    e.typicalValence? = none := by
  exact Element.typicalValence_unknown_of_atomicNumber_not_one_six_eight e h h6 h8

example : (Fintype.elems : Finset ElementSymbol).card = 118 := by
  decide

example : ∃ calibration : AxisCalibration wavenumberDim,
    calibration.coordinate 0 = calibration.unit.measure calibration.offset := by
  let calibration : AxisCalibration wavenumberDim :=
    { kind := .wavenumber
      dimension_ok := rfl
      unit := reciprocalMeter
      offset := 0
      step := 1
      step_ne_zero := by norm_num }
  exact ⟨calibration, AxisCalibration.coordinate_zero calibration⟩

example :
    ∃ record : SpectralRecord Element (Fin 2) frequencyDim,
      record.characterization.method = .ir := by
  let characterization : CharacterizationRecord Element (Fin 2) :=
    { method := .ir
      target := .phase .surface
      kind := .experimental
      sourceKind := .unknown
      status := .observation
      confidence := .medium
      observation := "adsorbate band"
      source := "paper spectrum"
      processing := "baseline corrected" }
  let axis : AxisCalibration frequencyDim :=
    { kind := .frequency
      dimension_ok := rfl
      unit := hertz
      offset := 0
      step := 1
      step_ne_zero := by norm_num }
  let spectrum : Spectrum frequencyDim :=
    { axis := axis
      signalUnit := relativeIntensity
      samples := [{ channel := 0, signal := ⟨1⟩ }]
      source := "paper spectrum"
      processing := "baseline corrected" }
  let record : SpectralRecord Element (Fin 2) frequencyDim :=
    { spectrum := spectrum
      characterization := characterization
      assignments := []
      spectroscopic := CharacterizationMethod.ir_isSpectroscopic }
  exact ⟨record, rfl⟩

example (p : Prop) (hp : p) :
    (ClaimEvidence.proved hp : ClaimEvidence p).status = .proved := by
  rfl

example (p : Prop) :
    (ClaimEvidence.assumed : ClaimEvidence p).proof? = none := by
  rfl

example (p : Prop) (hp : p) :
    (ClaimEvidence.proved hp : ClaimEvidence p).proof? = some ⟨hp⟩ := by
  exact ClaimEvidence.proof?_proved p hp

example (s : State) (h : canReact s) :
    (carbonConservationClaim s h).status = .proved := by
  rfl

example (claim : PaperClaim) :
    claim ∈ ClaimSet.byStatus [claim] claim.status := by
  exact (ClaimSet.mem_byStatus_iff [claim] claim.status claim).mpr ⟨by simp, rfl⟩

example (claim : PaperClaim) (h : claim.reference = none) :
    claim ∈ ClaimSet.missingReferences [claim] := by
  exact (ClaimSet.mem_missingReferences_iff [claim] claim).mpr ⟨by simp, h⟩

example (claim : PaperClaim) :
    ({ label := "case study"
       references := []
       assumptions := []
       reactionAssessment :=
         { reportedNature := .undetermined
           formalNature := .undetermined
           catalystIdentity := ""
           catalystRole := .undetermined
           catalyticEvidence :=
             { turnover := .unreported
               stability := .unreported
               nonConsumption := .unreported
               sourceKind := .unknown
               source := ""
               notes := "" }
           sourceKind := .unknown
           basis := ""
           source := ""
           confidence := .unreported }
       controls := []
       mechanisms := []
       mechanismLinks := []
       measurements := []
       characterizations := []
       spectra := []
       computations := []
       fittedParameters := []
       claims := [claim]
       measurementLinks := []
       characterizationLinks := []
       spectralLinks := []
       computationalLinks := []
       fittedParameterLinks := [] } : PaperCaseStudy).claims = [claim] := by
  rfl

example (s : State) (h : canReact s) :
    (carbonConservationClaim s h).reference = none := by
  rfl

example (p : Prop) (hp : p) :
    (PaperClaim.withReference
      { label := "claim"
        statement := p
        evidence := .proved hp
        sourceKind := .unknown
        source := "adapter"
        notes := "proved from model"
        reference := none }
      { citationKey := "example"
        title := "Example paper"
        authors := "Example authors"
        venue := "Example venue"
        year := 2026
        doi := none
        url := none }).reference.isSome := by
  rfl

example (s : State) (h : canReact s) :
    ∀ claim ∈ conservationClaims s h, claim.status = .proved := by
  exact conservationClaims_all_proved s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (paperCaseStudy A Rgas T s h).measurements = [] := by
  rfl

example :
    haruta1987Reference.doi = some "10.1246/cl.1987.405" := by
  rfl

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).claimReferencesComplete := by
  exact haruta1987Candidate_claimReferencesComplete A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).measurements =
      [haruta1987TemperatureMeasurement] := by
  exact haruta1987Candidate_measurements_include_low_temperature A Rgas T s h

example : haruta1987TemperatureMeasurement.2.sourceKind = .paper := by
  rfl

example :
    (exactEvidenceWithSourceKind (kelvin.measure 300) .assumed .theory
      "microkinetic theory" "theoretical temperature scale").sourceKind = .theory := by
  rfl

example :
    (exactEvidenceWithSourceKind (kelvin.measure 300) .experimental .citation
      "cited paper" "transcribed temperature").sourceKind = .citation := by
  rfl

example (s : State) (h : canReact s) :
    (carbonConservationClaim s h).sourceKind = .derived := by
  rfl

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).spectra = [] := by
  rfl

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).spectralLinks = [] := by
  rfl

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).linksReferenceClaims := by
  exact haruta1987Candidate_links_reference_claims A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).linksReferenceCharacterizations := by
  exact haruta1987Candidate_links_reference_characterizations A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).measurementsHaveClaimLinks := by
  exact haruta1987Candidate_measurement_links_cover_records A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).characterizationsHaveClaimLinks := by
  exact haruta1987Candidate_characterization_links_cover_records A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).mechanisms =
      [haruta1987BoundedMechanism] := by
  rfl

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).mechanismSourcesRecorded := by
  simp [PaperCaseStudy.mechanismSourcesRecorded, haruta1987CandidateCaseStudy,
    haruta1987BoundedMechanism, EvidenceSourceKind.isKnown]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).mechanismRecordsComplete := by
  simp [PaperCaseStudy.mechanismRecordsComplete, haruta1987CandidateCaseStudy,
    haruta1987BoundedMechanism]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).linksReferenceMechanisms := by
  exact haruta1987Candidate_links_reference_mechanisms A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).mechanismsHaveClaimLinks := by
  exact haruta1987Candidate_mechanism_links_cover_records A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).measurementLinksComplete := by
  simp [PaperCaseStudy.measurementLinksComplete, haruta1987CandidateCaseStudy]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).mechanismLinksComplete := by
  simp [PaperCaseStudy.mechanismLinksComplete, haruta1987CandidateCaseStudy,
    haruta1987MechanismClaimLink]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).hasMechanismRecord := by
  simp [PaperCaseStudy.hasMechanismRecord, haruta1987CandidateCaseStudy,
    haruta1987BoundedMechanism]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    ¬ (paperCaseStudy A Rgas T s h).hasMechanismRecord := by
  simp [PaperCaseStudy.hasMechanismRecord, paperCaseStudy]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).controlKindRecorded .catalystFree := by
  exact haruta1987Candidate_records_catalyst_free_control A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).controlKindRecorded .supportOnly := by
  exact haruta1987Candidate_records_support_only_control A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).coreControlsRecorded := by
  simp [PaperCaseStudy.coreControlsRecorded, PaperCaseStudy.controlsRecordKinds,
    PaperCaseStudy.coreControlKinds, PaperCaseStudy.controlKindRecorded,
    haruta1987CandidateCaseStudy, haruta1987Controls,
    haruta1987CatalystFreeControl, haruta1987SupportOnlyControl,
    haruta1987SubstrateOnlyControl]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).controlResultRecorded
      .catalystFree .unreported := by
  simp [PaperCaseStudy.controlResultRecorded, haruta1987CandidateCaseStudy,
    haruta1987Controls, haruta1987CatalystFreeControl,
    haruta1987SupportOnlyControl, haruta1987SubstrateOnlyControl]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).reactionAssessment.formalNature =
      .undetermined := by
  rfl

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).reactionAuditRecorded := by
  simp [PaperCaseStudy.reactionAuditRecorded, haruta1987CandidateCaseStudy,
    PaperCaseStudy.coreControlsRecorded, PaperCaseStudy.controlsRecordKinds,
    PaperCaseStudy.coreControlKinds, PaperCaseStudy.controlKindRecorded,
    haruta1987ReactionAssessment,
    haruta1987Controls, haruta1987CatalystFreeControl,
    haruta1987SupportOnlyControl, haruta1987SubstrateOnlyControl,
    EvidenceSourceKind.isKnown]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).reactionAuditReady := by
  refine ⟨?_, ?_, ?_⟩
  · exact by
      simp [PaperCaseStudy.reactionAuditRecorded, haruta1987CandidateCaseStudy,
        PaperCaseStudy.coreControlsRecorded, PaperCaseStudy.controlsRecordKinds,
        PaperCaseStudy.coreControlKinds, PaperCaseStudy.controlKindRecorded,
        haruta1987ReactionAssessment, haruta1987Controls,
        haruta1987CatalystFreeControl, haruta1987SupportOnlyControl,
        haruta1987SubstrateOnlyControl, EvidenceSourceKind.isKnown]
  · simp [PaperCaseStudy.controlSourcesRecorded, haruta1987CandidateCaseStudy,
      haruta1987Controls, haruta1987CatalystFreeControl,
      haruta1987SupportOnlyControl, haruta1987SubstrateOnlyControl,
      EvidenceSourceKind.isKnown]
  · simp [PaperCaseStudy.controlRecordsComplete, haruta1987CandidateCaseStudy,
      haruta1987Controls, haruta1987CatalystFreeControl,
      haruta1987SupportOnlyControl, haruta1987SubstrateOnlyControl]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).controlSourcesRecorded := by
  simp [PaperCaseStudy.controlSourcesRecorded, haruta1987CandidateCaseStudy,
    haruta1987Controls, haruta1987CatalystFreeControl,
    haruta1987SupportOnlyControl, haruta1987SubstrateOnlyControl,
    EvidenceSourceKind.isKnown]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).controlRecordsComplete := by
  simp [PaperCaseStudy.controlRecordsComplete, haruta1987CandidateCaseStudy,
    haruta1987Controls, haruta1987CatalystFreeControl,
    haruta1987SupportOnlyControl, haruta1987SubstrateOnlyControl]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).measurementSourcesRecorded := by
  simp [PaperCaseStudy.measurementSourcesRecorded, haruta1987CandidateCaseStudy,
    haruta1987TemperatureMeasurement, exactEvidenceWithSourceKind,
    EvidenceSourceKind.isKnown]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).characterizationSourcesRecorded := by
  simp [PaperCaseStudy.characterizationSourcesRecorded, haruta1987CandidateCaseStudy,
    haruta1987PreparationCharacterization, EvidenceSourceKind.isKnown]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).characterizationRecordsComplete := by
  simp [PaperCaseStudy.characterizationRecordsComplete, haruta1987CandidateCaseStudy,
    haruta1987PreparationCharacterization]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).spectralRecordsComplete := by
  simp [PaperCaseStudy.spectralRecordsComplete, haruta1987CandidateCaseStudy]

example (A Rgas T : ℝ) :
    AssumptionLedger.sourcesRecorded (rateAssumptions A Rgas T) := by
  simp [AssumptionLedger.sourcesRecorded, rateAssumptions, EvidenceSourceKind.isKnown]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    (haruta1987CandidateCaseStudy A Rgas T s h).reactionAssessment.catalyticEvidence.stability =
      .reported := by
  rfl

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    let study := haruta1987CandidateCaseStudy A Rgas T s h
    ¬ study.reactionAssessment.catalyticEvidence.turnover.isAvailable := by
  simp [haruta1987CandidateCaseStudy, haruta1987ReactionAssessment,
    CatalyticEvidenceStatus.isAvailable]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    let study := haruta1987CandidateCaseStudy A Rgas T s h
    ¬ study.reactionAssessment.catalyticEvidence.nonConsumption.isAvailable := by
  simp [haruta1987CandidateCaseStudy, haruta1987ReactionAssessment,
    CatalyticEvidenceStatus.isAvailable]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    ¬ (paperCaseStudy A Rgas T s h).reactionAuditRecorded := by
  simp [PaperCaseStudy.reactionAuditRecorded, paperCaseStudy]

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    ¬ (haruta1987CandidateCaseStudy A Rgas T s h).catalyticClassificationGate := by
  exact haruta1987Candidate_catalytic_gate_not_passed A Rgas T s h

example (A Rgas T : ℝ) (s : State) (h : canReact s) :
    ¬ (paperCaseStudy A Rgas T s h).claimReferencesComplete := by
  exact paperCaseStudy_has_missing_reference A Rgas T s h

example (s : State) :
    (reportedReactionDomainClaim s).status = .reported := by
  rfl

example {E S : Type} {d : Dimension} (assignment : PeakAssignment E S d) (spectrum : Spectrum d)
    (sample : SpectralSample d) (hmem : sample ∈ spectrum.samples)
    (hin : assignment.sampleInWindow spectrum sample) :
    assignment.hasSample spectrum := by
  exact PeakAssignment.hasSample_of_mem assignment spectrum sample hmem hin

example :
    (computationalRecord (exactInterval (joule.measure 1)) "DFT output" "adsorption energy"
      { method := .dft
        software := "Quantum Espresso"
        version := "7"
        settings := "PBE slab calculation"
        source := "simulation dataset"
        inputDescription := "relaxed surface geometry"
        notes := "cutoff and k-point settings recorded" }).evidence.kind = .computational := by
  rfl

example :
    (computationalRecord (exactInterval (joule.measure 1)) "DFT output" "adsorption energy"
      { method := .dft
        software := "Quantum Espresso"
        version := "7"
        settings := "PBE slab calculation"
        source := "simulation dataset"
        inputDescription := "relaxed surface geometry"
        notes := "cutoff and k-point settings recorded" }).evidence.sourceKind = .computation := by
  rfl

example :
    (fittedParameter
      (exactInterval (kelvin.measure 300))
      "rate fit"
      "temperature estimate"
      "Arrhenius model"
      "least-squares"
      "temperature sweep"
      "bounded nonlinear least squares"
      "SciPy"
      "1.13"
      "confidence interval retained").evidence.kind = .fitted := by
  rfl

example :
    (fittedParameter
      (exactInterval (kelvin.measure 300))
      "rate fit"
      "temperature estimate"
      "Arrhenius model"
      "least-squares"
      "temperature sweep"
      "bounded nonlinear least squares"
      "SciPy"
      "1.13"
      "confidence interval retained").evidence.sourceKind = .derived := by
  rfl

example (protonNumber : E → ℕ) (x : Isotope E)
    (hvalid : Isotope.Valid protonNumber x) :
    Isotope.neutronCount protonNumber x + protonNumber x.element = x.massNumber := by
  exact Isotope.neutronCount_add_protons protonNumber x hvalid

example :
    Isotope.neutronCount (fun e : Element => e.atomicNumber)
      (Element.carbon.isotope 12) = 6 := by
  norm_num [Element.isotope, Element.carbon, Isotope.neutronCount]

example :
    Isotope.Valid (fun e : Element => e.atomicNumber) (Element.oxygen.isotope 16) := by
  apply Element.isotope_valid
  norm_num [Element.oxygen]

example (M : MolecularGraph V A) (u v : V) :
    bonded M u v ↔ bonded M v u := by
  exact bonded_iff_symmetric M u v

example (M : MolecularGraph V A) (u : V) :
    ¬ bonded M u u := by
  exact not_bonded_self M u

example (M : MolecularGraph V A) (u v : V) (hbond : bonded M u v) :
    0 < valence M u := by
  exact valence_pos_of_bond M u v hbond

example (M : MolecularGraph V A) (u : V)
    (h : ∀ v, M.bond u v = none) :
    valence M u = 0 := by
  exact valence_zero_of_no_bonds M u h

example (M : MolecularGraph V A) (maxValence : A → ℕ)
    (hbound : ValenceBound M maxValence) (u : V) :
    valence M u ≤ maxValence (M.atom u) := by
  exact hbound u

example (M : MolecularGraph V A) (a : A) :
    0 ≤ atomCount M a := by
  exact atomCount_nonneg M a

example [DecidableEq E] (M : IsotopicMolecule V E) (e : E) :
    0 ≤ elementCount M e := by
  exact elementCount_nonneg M e

example (M N : MolecularGraph V A) (weight : A → ℕ)
    (hlabels : ∀ v, M.atom v = N.atom v) :
    weightedAtomCount M weight = weightedAtomCount N weight := by
  exact weightedAtomCount_eq_of_atom_eq M N weight hlabels

example [DecidableEq E] (M N : IsotopicMolecule V E) (weight : E → ℕ)
    (hlabels : ∀ v, (M.atom v).element = (N.atom v).element) :
    weightedElementCount M weight = weightedElementCount N weight := by
  exact weightedElementCount_eq_of_element_eq M N weight hlabels

example {T : Type} (G : SiteGraph V T)
    (s : SurfaceState (V := V) (A := A)) (u v : V) (a : A)
    (hlegal : canDiffuse G s u v a) :
    totalMaterial (diffuse s u v a) = totalMaterial s := by
  exact diffuse_conserves G s u v a hlegal

example {T : Type} (G : SiteGraph V T)
    (s : SurfaceState (V := V) (A := A)) (u v : V) (a : A)
    (hlegal : canDiffuse G s u v a) :
    siteLoad (diffuse s u v a).surface v ≤ s.capacity v := by
  exact diffuse_destination_capacity G s u v a hlegal

example {T : Type} (G : SiteGraph V T)
    (s : SurfaceState (V := V) (A := A)) (u v : V) (a : A)
    (hbounded : SiteBounded s.capacity s.surface)
    (hlegal : canDiffuse G s u v a) :
    SiteBounded s.capacity (diffuse s u v a).surface := by
  exact diffuse_preserves_capacity G s u v a hbounded hlegal

example {T : Type} (G : SiteGraph V T)
    (s : SurfaceState (V := V) (A := A)) (u v : V) (a : A)
    (hlegal : canDiffuse G s u v a) :
    totalMaterial ((diffusionStep G u v a).next s) = totalMaterial s := by
  exact (diffusionStep G u v a).preserve s hlegal

example (s : SurfaceState (V := V) (A := A)) (u : V)
    (hlegal : canDeactivateSite s u) :
    totalMaterial ((deactivateSiteStep u).next s) = totalMaterial s := by
  exact (deactivateSiteStep u).preserve s hlegal

example (s : SurfaceState (V := V) (A := A)) (u : V)
    (hbounded : SiteBounded s.capacity s.surface)
    (hlegal : canDeactivateSite s u) :
    SiteBounded (deactivateSite s u).capacity (deactivateSite s u).surface := by
  exact deactivateSite_preserves_capacity s u hbounded hlegal

example {T : Type} (s : SurfaceDefectState V A T) (w : V)
    (hlegal : canApplyVacancy s w) :
    totalMaterial ((vacancyStep w).next s).phase = totalMaterial s.phase := by
  exact (vacancyStep w).preserve s hlegal

example {T : Type} (s : SurfaceDefectState V A T) (w : V)
    (hbounded : SiteBounded s.phase.capacity s.phase.surface)
    (hlegal : canApplyVacancy s w) :
    SiteBounded (applyVacancy s w).phase.capacity (applyVacancy s w).phase.surface := by
  exact applyVacancy_capacity_preserves s w hbounded hlegal

example {T : Type} (s : SurfaceDefectState V A T) (w v : V) :
    ¬ Adjacent (applyVacancy s w).graph w v := by
  exact applyVacancy_incident_edge_removed s w v

example {T : Type} (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A) (path : List (SpeciesStep V A))
    (hb : SiteBounded capacity h)
    (hvalid : ValidSpeciesGraphPath G capacity h path) :
    SiteBounded capacity (runSpeciesGraphPath G capacity h path) := by
  exact runSpeciesGraphPath_bounded G capacity h path hb hvalid

example {T : Type} (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A) (path : List (SpeciesStep V A)) :
    runSpeciesGraphPath G capacity h path =
      Lean4Catalysis.Catalysis.ElementarySteps.run
        (speciesPathSteps G capacity path) h := by
  exact runSpeciesGraphPath_eq_elementaryRun G capacity h path

example {T : Type} (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A) (path : List (SpeciesStep V A))
    (hvalid : ValidSpeciesGraphPath G capacity h path) :
    ValidPath h (speciesPathSteps G capacity path) := by
  exact validSpeciesGraphPath_to_validPath G capacity h path hvalid

example {V : ℕ} (s : GasState V) (path : List (AdsStep V)) :
    runAds s path =
      Lean4Catalysis.Catalysis.ElementarySteps.run
        (adsorptionPathSteps path) s := by
  exact runAds_eq_elementaryRun s path

example {V : ℕ} (s : GasState V) (path : List (AdsStep V))
    (hvalid : ValidAds s path) :
    ValidPath s (adsorptionPathSteps path) := by
  exact validAds_to_validPath s path hvalid

example {E nS : ℕ} (steps : List (Step E nS)) (rate : Step E nS → ℝ)
    (c : Concentration nS) (s : Fin nS) :
    vectorField (stepRateLaw steps rate) c s = speciesRate steps rate s := by
  exact speciesRate_eq_vectorField_stepRateLaw steps rate c s

example {E nS : ℕ} (comp : SpeciesSet E nS)
    (steps : List (Step E nS)) (rate : Step E nS → ℝ) (e : Fin E)
    (hbal : ∀ st ∈ steps, st.rxn.balanced)
    (hcomp : ∀ st ∈ steps, st.rxn.comp = comp) :
    IsConserved (stepRateLaw steps rate) (fun s => (comp s e : ℝ)) := by
  exact stepRateLaw_isConserved comp steps rate e hbal hcomp

example {n m : ℕ} (R : RateLaw n m) (c : Concentration n)
    (dt bound : ℝ) (hc : NonnegativeState c)
    (hdt : 0 ≤ dt) (hstep : dt * bound ≤ 1)
    (hdecay : DecayBound R bound) :
    NonnegativeState (eulerStep R dt c) := by
  exact eulerStep_nonnegative_of_decayBound R c dt bound hc hdt hstep hdecay

example {n m : ℕ} (R : RateLaw n m) (solution : ODESolution R)
    (weight : Fin n → ℝ) (hcon : IsConserved R weight) :
    solution.hasConservedDerivative weight := by
  exact solution.hasConservedDerivative_of_isConserved weight hcon

example {n m : ℕ} (R : RateLaw n m) (solution : ODESolution R)
    (weight : Fin n → ℝ) (hcon : IsConserved R weight) (t : ℝ) :
    HasDerivAt (fun τ => ∑ i, weight i * solution.state τ i) 0 t := by
  exact solution.invariant_hasDerivAt weight hcon t

example {n m : ℕ} (R : RateLaw n m) (solution : ODESolution R)
    (weight : Fin n → ℝ) (hcon : IsConserved R weight) (t : ℝ) :
    (∑ i, weight i * solution.state t i) =
      ∑ i, weight i * solution.initialState i := by
  exact solution.invariant_constant_of_isConserved weight hcon t

example (A Rgas T : ℝ)
    (h : AssumptionLedger.Satisfies (rateAssumptions A Rgas T)) :
    0 ≤ A ∧ 0 < Rgas ∧ 0 < T := by
  exact rateAssumptions_extract A Rgas T h

example (A Rgas T Ea₁ Ea₂ : ℝ) (s : State)
    (h : AssumptionLedger.Satisfies (rateAssumptions A Rgas T))
    (hEa : Ea₁ ≤ Ea₂) :
    rate A Ea₂ Rgas T s ≤ rate A Ea₁ Rgas T s := by
  exact rate_mono_barrier_of_assumptions A Rgas T Ea₁ Ea₂ s h hEa

end Lean4CatalysisTests
