/-
Copyright (c) 2026 yhong-ut. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yhong-ut
-/

import Lean4catalysis.Catalysis.ElementarySteps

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
