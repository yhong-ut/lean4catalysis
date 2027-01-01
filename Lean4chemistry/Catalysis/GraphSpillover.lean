/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Catalysis.Occupancy
import Lean4chemistry.Catalysis.MultiOccupancy
import Lean4chemistry.Catalysis.ElementarySteps
import Lean4chemistry.Foundations.Graphs
import Mathlib.Tactic

/-!
# Graph-based spillover paths

The original spillover prototype uses an untyped list of donor and receiver
sites. This layer adds a site graph, capacities, and a legality predicate to
every migration in a path.
-/

namespace Lean4Chemistry.Catalysis.GraphSpillover

open Lean4Chemistry.Catalysis.SurfaceOccupancy
open Lean4Chemistry.Catalysis.MultiOccupancy
open Lean4Chemistry.Foundations.Graphs

variable {V T A : Type} [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A]

def runGraphPath (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) : List (V × V) → Occupancy V
  | [] => h
  | (u, v) :: rest => runGraphPath G capacity (move h u v) rest

inductive ValidGraphPath (G : SiteGraph V T) (capacity : V → ℕ) :
    Occupancy V → List (V × V) → Prop
  | nil (h : Occupancy V) : ValidGraphPath G capacity h []
  | cons (h : Occupancy V) (u v : V) (rest : List (V × V))
      (hlegal : LegalMove G capacity h u v)
      (tail : ValidGraphPath G capacity (move h u v) rest) :
      ValidGraphPath G capacity h ((u, v) :: rest)

theorem runGraphPath_conserves (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) (path : List (V × V))
    (hvalid : ValidGraphPath G capacity h path) :
    total (runGraphPath G capacity h path) = total h := by
  induction hvalid with
  | nil => rfl
  | @cons h u v rest hlegal tail ih =>
    simp only [runGraphPath]
    exact ih.trans (legal_move_preserves_total G capacity h u v hlegal)

theorem runGraphPath_bounded (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) (path : List (V × V))
    (hb : Bounded capacity h)
    (hvalid : ValidGraphPath G capacity h path) :
    Bounded capacity (runGraphPath G capacity h path) := by
  induction hvalid with
  | nil => exact hb
  | @cons h u v rest hlegal tail ih =>
    simp only [runGraphPath]
    apply ih
    exact legal_move_preserves_bounded G capacity h u v hb hlegal

structure SpeciesStep (V A : Type) where
  donor : V
  receiver : V
  species : A

def runSpeciesGraphPath (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A) : List (SpeciesStep V A) → SiteOccupancy V A
  | [] => h
  | step :: rest =>
      runSpeciesGraphPath G capacity
        (moveSpecies h step.donor step.receiver step.species) rest

inductive ValidSpeciesGraphPath (G : SiteGraph V T) (capacity : V → ℕ) :
    SiteOccupancy V A → List (SpeciesStep V A) → Prop
  | nil (h : SiteOccupancy V A) : ValidSpeciesGraphPath G capacity h []
  | cons (h : SiteOccupancy V A) (step : SpeciesStep V A)
      (rest : List (SpeciesStep V A))
      (hlegal : LegalSpeciesMove G capacity h step.donor step.receiver step.species)
      (tail : ValidSpeciesGraphPath G capacity
        (moveSpecies h step.donor step.receiver step.species) rest) :
      ValidSpeciesGraphPath G capacity h (step :: rest)

theorem runSpeciesGraphPath_conserves (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A) (path : List (SpeciesStep V A))
    (hvalid : ValidSpeciesGraphPath G capacity h path) :
    totalSpecies (runSpeciesGraphPath G capacity h path) = totalSpecies h := by
  induction hvalid with
  | nil => rfl
  | @cons h step rest hlegal tail ih =>
    simp only [runSpeciesGraphPath]
    exact ih.trans (legal_moveSpecies_total G capacity h
      step.donor step.receiver step.species hlegal)

theorem runSpeciesGraphPath_bounded (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A) (path : List (SpeciesStep V A))
    (hb : SiteBounded capacity h)
    (hvalid : ValidSpeciesGraphPath G capacity h path) :
    SiteBounded capacity (runSpeciesGraphPath G capacity h path) := by
  induction hvalid with
  | nil => exact hb
  | @cons h step rest hlegal tail ih =>
    simp only [runSpeciesGraphPath]
    apply ih
    exact legal_moveSpecies_bounded G capacity h
      step.donor step.receiver step.species hb hlegal

/-!
## Bridge to generic elementary steps

The multispecies spillover path engine predates the generic mechanism path
engine. These adapters preserve its public API while making each legal graph
move available as an `ElementaryStep` with the same total-species invariant.
-/

def speciesDiffusionStep (G : SiteGraph V T) (capacity : V → ℕ)
    (step : SpeciesStep V A) :
    Lean4Chemistry.Catalysis.ElementarySteps.ElementaryStep
      (SiteOccupancy V A) totalSpecies where
  legal := fun h => LegalSpeciesMove G capacity h step.donor step.receiver step.species
  next := fun h => moveSpecies h step.donor step.receiver step.species
  preserve := fun h hlegal =>
    legal_moveSpecies_total G capacity h step.donor step.receiver step.species hlegal

def speciesPathSteps (G : SiteGraph V T) (capacity : V → ℕ)
    (path : List (SpeciesStep V A)) :
    List (Lean4Chemistry.Catalysis.ElementarySteps.ElementaryStep
      (SiteOccupancy V A) totalSpecies) :=
  path.map (speciesDiffusionStep G capacity)

theorem runSpeciesGraphPath_eq_elementaryRun
    (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A) (path : List (SpeciesStep V A)) :
    runSpeciesGraphPath G capacity h path =
      Lean4Chemistry.Catalysis.ElementarySteps.run
        (speciesPathSteps G capacity path) h := by
  induction path generalizing h with
  | nil => rfl
  | cons step rest ih =>
    simp only [runSpeciesGraphPath, speciesPathSteps, List.map_cons,
      Lean4Chemistry.Catalysis.ElementarySteps.run]
    exact ih (moveSpecies h step.donor step.receiver step.species)

theorem validSpeciesGraphPath_to_validPath
    (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A) (path : List (SpeciesStep V A))
    (hvalid : ValidSpeciesGraphPath G capacity h path) :
    Lean4Chemistry.Catalysis.ElementarySteps.ValidPath h
      (speciesPathSteps G capacity path) := by
  induction hvalid with
  | nil => exact Lean4Chemistry.Catalysis.ElementarySteps.ValidPath.nil _
  | @cons h step rest hlegal tail ih =>
    apply Lean4Chemistry.Catalysis.ElementarySteps.ValidPath.cons h
      (speciesDiffusionStep G capacity step)
      (speciesPathSteps G capacity rest)
    · exact hlegal
    · exact ih

end Lean4Chemistry.Catalysis.GraphSpillover

