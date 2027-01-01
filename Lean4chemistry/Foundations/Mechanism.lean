/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Foundations.ReactionNetworks
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Phase 5 (first slice): formal reaction mechanisms

A mechanism proposes reachability: state `y` is reachable from `x` via
some list of balanced steps. Only the proposed steps are listed — never
an enumeration of all reactions.

Theorems: reachability preserves elements, is reflexive and transitive,
and a concrete zero-net cycle restores the state (checked by `decide`).
-/

namespace Lean4Chemistry.Foundations.Mechanism

open Lean4Chemistry.Foundations.Stoichiometry
open Lean4Chemistry.Foundations.ReactionNetworks

variable {E nS : ℕ}

/-- `y` is reachable from `x` via some balanced step list. -/
def Reachable (comp : SpeciesSet E nS) (x y : Fin nS → ℤ) : Prop :=
  ∃ steps : List (Step E nS),
    (∀ st ∈ steps, st.rxn.balanced) ∧
    (∀ st ∈ steps, st.rxn.comp = comp) ∧
    runSteps steps x = y

/-- Reachability is reflexive. -/
theorem reachable_refl (comp : SpeciesSet E nS) (x : Fin nS → ℤ) :
    Reachable comp x x :=
  ⟨[], fun st hm => by simp at hm, fun st hm => by simp at hm, rfl⟩

/-- Reachability is transitive (path concatenation). -/
theorem reachable_trans (comp : SpeciesSet E nS) (x y z : Fin nS → ℤ)
    (hxy : Reachable comp x y) (hyz : Reachable comp y z) :
    Reachable comp x z := by
  obtain ⟨s1, h1b, h1c, e1⟩ := hxy
  obtain ⟨s2, h2b, h2c, e2⟩ := hyz
  refine ⟨s1 ++ s2, fun st hm => ?_, fun st hm => ?_,
    by rw [runSteps_append, e1, e2]⟩
  · exact (List.mem_append.mp hm).elim (h1b st) (h2b st)
  · exact (List.mem_append.mp hm).elim (h1c st) (h2c st)

/-- Reachable states have identical element content. -/
theorem reachable_conserves (comp : SpeciesSet E nS) (x y : Fin nS → ℤ)
    (e : Fin E) (h : Reachable comp x y) :
    elemContent comp x e = elemContent comp y e := by
  obtain ⟨steps, hb, hc, rfl⟩ := h
  exact (runSteps_conserves comp x steps hb hc e).symm

/-- A concrete futile cycle: form water, then un-form it. -/
def futileCycle : List (Step 2 3) :=
  [{ rxn := waterFormation, extent := 1 }, { rxn := waterFormation, extent := -1 }]

/-- The futile cycle restores every state (checked by computation). -/
theorem futileCycle_restores (x : Fin 3 → ℤ) :
    runSteps futileCycle x = x := by
  apply runSteps_of_zero_net
  decide

end Lean4Chemistry.Foundations.Mechanism
