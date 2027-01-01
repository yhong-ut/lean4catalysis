/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Catalysis.PhaseState
import Lean4chemistry.Catalysis.GraphDefects
import Mathlib.Tactic

/-!
# Elementary transition paths

A mechanism is a list of typed state transitions. Each transition carries its
legality predicate and a proof that it preserves a declared invariant. This
keeps execution separate from the chemistry-specific construction of steps.
-/

namespace Lean4Chemistry.Catalysis.ElementarySteps

structure ElementaryStep (State : Type) (Inv : State → ℕ) where
  legal : State → Prop
  next : State → State
  preserve : ∀ s, legal s → Inv (next s) = Inv s

def run {State : Type} {Inv : State → ℕ} :
    List (ElementaryStep State Inv) → State → State
  | [], s => s
  | step :: rest, s => run rest (step.next s)

inductive ValidPath {State : Type} {Inv : State → ℕ} :
    State → List (ElementaryStep State Inv) → Prop
  | nil (s : State) : ValidPath s []
  | cons (s : State) (step : ElementaryStep State Inv)
      (rest : List (ElementaryStep State Inv))
      (hlegal : step.legal s)
      (tail : ValidPath (step.next s) rest) :
      ValidPath s (step :: rest)

theorem run_preserves {State : Type} {Inv : State → ℕ}
    (s : State) (steps : List (ElementaryStep State Inv))
    (hvalid : ValidPath s steps) :
    Inv (run steps s) = Inv s := by
  induction hvalid with
  | nil => rfl
  | @cons s step rest hlegal tail ih =>
    simp only [run]
    exact ih.trans (step.preserve s hlegal)

theorem run_append {State : Type} {Inv : State → ℕ}
    (left right : List (ElementaryStep State Inv)) (s : State) :
    run (left ++ right) s = run right (run left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.cons_append, run]
    exact ih (step.next s)

/- A general invariant-valued step for mechanisms with several conserved
   quantities at once. -/
structure InvariantStep (State Inv : Type) (measure : State → Inv) where
  legal : State → Prop
  next : State → State
  preserve : ∀ s, legal s → measure (next s) = measure s

def runInvariant {State Inv : Type} {measure : State → Inv} :
    List (InvariantStep State Inv measure) → State → State
  | [], s => s
  | step :: rest, s => runInvariant rest (step.next s)

inductive ValidInvariantPath {State Inv : Type} {measure : State → Inv} :
    State → List (InvariantStep State Inv measure) → Prop
  | nil (s : State) : ValidInvariantPath s []
  | cons (s : State) (step : InvariantStep State Inv measure)
      (rest : List (InvariantStep State Inv measure))
      (hlegal : step.legal s)
      (tail : ValidInvariantPath (step.next s) rest) :
      ValidInvariantPath s (step :: rest)

theorem runInvariant_preserves {State Inv : Type} {measure : State → Inv}
    (s : State) (steps : List (InvariantStep State Inv measure))
    (hvalid : ValidInvariantPath s steps) :
    measure (runInvariant steps s) = measure s := by
  induction hvalid with
  | nil => rfl
  | @cons s step rest hlegal tail ih =>
    simp only [runInvariant]
    exact ih.trans (step.preserve s hlegal)

/-- The typed adsorption transition as an elementary step. -/
def adsorptionStep {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (u : V) (a : A) :
    ElementaryStep
      (Lean4Chemistry.Catalysis.PhaseState.SurfaceState (V := V) (A := A))
      (Lean4Chemistry.Catalysis.PhaseState.totalMaterial (V := V) (A := A)) where
  legal := fun s => Lean4Chemistry.Catalysis.PhaseState.canAdsorb s u a
  next := fun s => Lean4Chemistry.Catalysis.PhaseState.adsorb s u a
  preserve := fun s h => Lean4Chemistry.Catalysis.PhaseState.adsorb_conserves s u a h

/-- The typed desorption transition as an elementary step. -/
def desorptionStep {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (u : V) (a : A) :
    ElementaryStep
      (Lean4Chemistry.Catalysis.PhaseState.SurfaceState (V := V) (A := A))
      (Lean4Chemistry.Catalysis.PhaseState.totalMaterial (V := V) (A := A)) where
  legal := fun s => Lean4Chemistry.Catalysis.PhaseState.canDesorb s u a
  next := fun s => Lean4Chemistry.Catalysis.PhaseState.desorb s u a
  preserve := fun s h => Lean4Chemistry.Catalysis.PhaseState.desorb_conserves s u a h

/- A one-site surface conversion, such as an elementary adsorbate reaction. -/
def surfaceExchangeStep {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (u : V) (source target : A) :
    ElementaryStep
      (Lean4Chemistry.Catalysis.PhaseState.SurfaceState (V := V) (A := A))
      (Lean4Chemistry.Catalysis.PhaseState.totalMaterial (V := V) (A := A)) where
  legal := fun s => Lean4Chemistry.Catalysis.PhaseState.canExchange s u source target
  next := fun s => Lean4Chemistry.Catalysis.PhaseState.exchange s u source target
  preserve := fun s h =>
    Lean4Chemistry.Catalysis.PhaseState.exchange_conserves s u source target h

/- A graph diffusion event in the same phase-state transition framework. -/
def diffusionStep {V A T : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A]
    (G : Lean4Chemistry.Foundations.Graphs.SiteGraph V T)
    (u v : V) (a : A) :
    ElementaryStep
      (Lean4Chemistry.Catalysis.PhaseState.SurfaceState (V := V) (A := A))
      (Lean4Chemistry.Catalysis.PhaseState.totalMaterial (V := V) (A := A)) where
  legal := fun s => Lean4Chemistry.Catalysis.PhaseState.canDiffuse G s u v a
  next := fun s => Lean4Chemistry.Catalysis.PhaseState.diffuse s u v a
  preserve := fun s h =>
    Lean4Chemistry.Catalysis.PhaseState.diffuse_conserves G s u v a h

/- A defect event disables an empty site while preserving material. -/
def deactivateSiteStep {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (u : V) :
    ElementaryStep
      (Lean4Chemistry.Catalysis.PhaseState.SurfaceState (V := V) (A := A))
      (Lean4Chemistry.Catalysis.PhaseState.totalMaterial (V := V) (A := A)) where
  legal := fun s => Lean4Chemistry.Catalysis.PhaseState.canDeactivateSite s u
  next := fun s => Lean4Chemistry.Catalysis.PhaseState.deactivateSite s u
  preserve := fun s h =>
    Lean4Chemistry.Catalysis.PhaseState.deactivateSite_conserves s u h

/- A graph vacancy and its occupancy-capacity update as one elementary step. -/
def vacancyStep {V A T : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (w : V) :
    ElementaryStep
      (Lean4Chemistry.Catalysis.GraphDefects.SurfaceDefectState V A T)
      (fun s => Lean4Chemistry.Catalysis.PhaseState.totalMaterial s.phase) where
  legal := fun s => Lean4Chemistry.Catalysis.GraphDefects.canApplyVacancy s w
  next := fun s => Lean4Chemistry.Catalysis.GraphDefects.applyVacancy s w
  preserve := fun s h =>
    Lean4Chemistry.Catalysis.GraphDefects.applyVacancy_material_conserves s w h

end Lean4Chemistry.Catalysis.ElementarySteps

