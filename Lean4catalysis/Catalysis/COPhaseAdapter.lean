/-
Copyright (c) 2026 yhong-ut. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yhong-ut
-/

import Lean4catalysis.Catalysis.COOxidation
import Lean4catalysis.Catalysis.ElementarySteps
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Typed gas-surface entry points for CO oxidation

This module connects the CO paper adapter to the generic typed phase-state
API. It deliberately uses one finite site as a small bridge. The adapter does
not claim to encode a realistic particle geometry or the complete gas-phase
mechanism.
-/

namespace Lean4Catalysis.Catalysis.COPhaseAdapter

open Lean4Catalysis.Catalysis.ElementarySteps
open Lean4Catalysis.Catalysis.MultiOccupancy
open Lean4Catalysis.Catalysis.PhaseState
open Lean4Catalysis.Catalysis.COOxidation
open Lean4Catalysis.Foundations.Graphs

inductive Species
  | co
  | oxygen
  | co2
  deriving DecidableEq, Fintype, Repr

abbrev Site := Fin 1
abbrev State := SurfaceState (V := Site) (A := Species)

def coSite : Site := ⟨0, by omega⟩

def canAdsorbCO (s : State) : Prop :=
  canAdsorb s coSite Species.co

def adsorbCO (s : State) : State :=
  adsorb s coSite Species.co

def canDesorbCO (s : State) : Prop :=
  canDesorb s coSite Species.co

def desorbCO (s : State) : State :=
  desorb s coSite Species.co

def surfaceOxidize (h : SiteOccupancy Site Species) :
    SiteOccupancy Site Species :=
  surfaceAdd
    (surfaceRemove (surfaceRemove h coSite Species.co) coSite Species.oxygen)
    coSite Species.co2

def canOxidizeCO (s : State) : Prop :=
  0 < s.surface (coSite, Species.co) ∧
    0 < s.surface (coSite, Species.oxygen)

def oxidizeCO (s : State) : State :=
  { s with surface := surfaceOxidize s.surface }

def toCOState (s : State) : Lean4Catalysis.Catalysis.COOxidation.State :=
  { co := s.surface (coSite, Species.co)
    oxygen := s.surface (coSite, Species.oxygen)
    co2 := s.surface (coSite, Species.co2) }

def phaseAtomInvariant (s : State) : AtomInvariant :=
  atomInvariant (toCOState s)

theorem coState_ext {a b : Lean4Catalysis.Catalysis.COOxidation.State}
    (hco : a.co = b.co) (hoxygen : a.oxygen = b.oxygen)
    (hco2 : a.co2 = b.co2) : a = b := by
  cases a
  cases b
  simp_all

theorem oxidizeCO_toCOState (s : State) (_h : canOxidizeCO s) :
    toCOState (oxidizeCO s) = react (toCOState s) := by
  unfold toCOState oxidizeCO surfaceOxidize canOxidizeCO at *
  apply coState_ext <;> simp [react, surfaceAdd, surfaceRemove, coSite]

theorem oxidizeCO_atomInvariant_conserved (s : State) (h : canOxidizeCO s) :
    phaseAtomInvariant (oxidizeCO s) = phaseAtomInvariant s := by
  rw [show phaseAtomInvariant (oxidizeCO s) =
      atomInvariant (react (toCOState s)) by
        unfold phaseAtomInvariant
        rw [oxidizeCO_toCOState s h]]
  exact atomInvariant_conserved (toCOState s) ⟨h.1, h.2⟩

theorem oxidizeCO_occupied_decreases (s : State) (h : canOxidizeCO s) :
    totalSpecies (oxidizeCO s).surface + 1 = totalSpecies s.surface := by
  unfold oxidizeCO surfaceOxidize
  have hco : 0 < s.surface (coSite, Species.co) := h.1
  have hoxygen : 0 < s.surface (coSite, Species.oxygen) := h.2
  have ho : 0 < (surfaceRemove s.surface coSite Species.co)
      (coSite, Species.oxygen) := by
    simpa [surfaceRemove] using h.2
  rw [surfaceAdd_total,
    surfaceRemove_total (surfaceRemove s.surface coSite Species.co)
      coSite Species.oxygen ho,
    surfaceRemove_total s.surface coSite Species.co hco]
  have htotal : s.surface (coSite, Species.co) +
      s.surface (coSite, Species.oxygen) ≤ totalSpecies s.surface := by
    have hsum := Finset.sum_le_sum_of_subset
      (s := ({(coSite, Species.co), (coSite, Species.oxygen)} :
        Finset (Site × Species))) (t := Finset.univ)
      (f := fun p => s.surface p) (Finset.subset_univ _)
    simpa [totalSpecies, coSite, Species] using hsum
  have htotal_ge : 2 ≤ totalSpecies s.surface := by omega
  omega

abbrev GraphState (V : Type) := SurfaceState (V := V) (A := Species)

def canDiffuseCO {V T : Type} [Fintype V] [DecidableEq V]
    (G : SiteGraph V T) (s : GraphState V) (u v : V) : Prop :=
  canDiffuse G s u v Species.co

def diffuseCO {V : Type} [Fintype V] [DecidableEq V]
    (s : GraphState V) (u v : V) : GraphState V :=
  diffuse s u v Species.co

def coDiffusionStep {V T : Type} [Fintype V] [DecidableEq V]
    (G : SiteGraph V T) (u v : V) :
    ElementaryStep (GraphState V)
      (totalMaterial (V := V) (A := Species)) :=
  diffusionStep G u v Species.co

theorem diffuseCO_conserves {V T : Type} [Fintype V] [DecidableEq V]
    (G : SiteGraph V T) (s : GraphState V) (u v : V)
    (h : canDiffuseCO G s u v) :
    totalMaterial (diffuseCO s u v) = totalMaterial s := by
  exact diffuse_conserves G s u v Species.co h

theorem diffuseCO_preserves_capacity {V T : Type} [Fintype V] [DecidableEq V]
    (G : SiteGraph V T) (s : GraphState V) (u v : V)
    (hbounded : SiteBounded s.capacity s.surface)
    (h : canDiffuseCO G s u v) :
    SiteBounded s.capacity (diffuseCO s u v).surface := by
  exact diffuse_preserves_capacity G s u v Species.co hbounded h

theorem coDiffusionStep_preserves {V T : Type} [Fintype V] [DecidableEq V]
    (G : SiteGraph V T) (s : GraphState V) (u v : V)
    (h : canDiffuseCO G s u v) :
    totalMaterial ((coDiffusionStep G u v).next s) = totalMaterial s := by
  exact (coDiffusionStep G u v).preserve s h

def coAdsorptionStep :
    ElementaryStep State (totalMaterial (V := Site) (A := Species)) :=
  adsorptionStep coSite Species.co

def coDesorptionStep :
    ElementaryStep State (totalMaterial (V := Site) (A := Species)) :=
  desorptionStep coSite Species.co

theorem adsorbCO_conserves (s : State) (h : canAdsorbCO s) :
    totalMaterial (adsorbCO s) = totalMaterial s := by
  exact adsorb_conserves s coSite Species.co h

theorem adsorbCO_site_capacity (s : State) (h : canAdsorbCO s) :
    siteLoad (adsorbCO s).surface coSite ≤ s.capacity coSite := by
  exact adsorb_capacity_at s coSite Species.co h

theorem desorbCO_conserves (s : State) (h : canDesorbCO s) :
    totalMaterial (desorbCO s) = totalMaterial s := by
  exact desorb_conserves s coSite Species.co h

theorem coAdsorptionStep_preserves (s : State) (h : canAdsorbCO s) :
    totalMaterial (coAdsorptionStep.next s) = totalMaterial s := by
  exact coAdsorptionStep.preserve s h

theorem coDesorptionStep_preserves (s : State) (h : canDesorbCO s) :
    totalMaterial (coDesorptionStep.next s) = totalMaterial s := by
  exact coDesorptionStep.preserve s h

end Lean4Catalysis.Catalysis.COPhaseAdapter
