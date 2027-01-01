/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Foundations.Stoichiometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Phase 1 (continued): reaction networks

A network is any list of reaction steps; each step fires a reaction
with an integer extent. No enumeration of "all possible reactions" is
needed: conservation is proved once, for every balanced step, and a
concrete mechanism only lists its own steps.

Theorem: executing any list of balanced steps preserves every element.
-/

namespace Lean4Chemistry.Foundations.ReactionNetworks

open Lean4Chemistry.Foundations.Stoichiometry

variable {E nS : ℕ}

/-- A reaction step: which reaction fires and with what extent. -/
structure Step (E nS : ℕ) where
  rxn : Reaction E nS
  extent : ℤ

/-- Element content of a state: total atoms of `e` across species. -/
def elemContent (comp : SpeciesSet E nS) (x : Fin nS → ℤ) (e : Fin E) : ℤ :=
  ∑ s, x s * (comp s e : ℤ)

/-- Apply one step: `x' = x + k * ν`. -/
def applyStep (x : Fin nS → ℤ) (st : Step E nS) : Fin nS → ℤ :=
  fun s => x s + st.extent * st.rxn.net s

/-- Run a whole list of steps in order. -/
def runSteps : List (Step E nS) → (Fin nS → ℤ) → (Fin nS → ℤ)
  | [], x => x
  | st :: rest, x => runSteps rest (applyStep x st)

/-- Total net change of a step list per species. -/
def netChange : List (Step E nS) → Fin nS → ℤ
  | [], _ => 0
  | st :: rest, s => st.extent * st.rxn.net s + netChange rest s

/-- Running steps appends correctly: concatenation is composition. -/
theorem runSteps_append (l₁ l₂ : List (Step E nS)) (x : Fin nS → ℤ) :
    runSteps (l₁ ++ l₂) x = runSteps l₂ (runSteps l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons st rest ih =>
    calc runSteps ((st :: rest) ++ l₂) x
        = runSteps (rest ++ l₂) (applyStep x st) := rfl
      _ = runSteps l₂ (runSteps rest (applyStep x st)) := ih _
      _ = runSteps l₂ (runSteps (st :: rest) x) := rfl

/-- Running steps adds exactly the total net change. -/
theorem runSteps_apply (steps : List (Step E nS)) (x : Fin nS → ℤ) (s : Fin nS) :
    runSteps steps x s = x s + netChange steps s := by
  induction steps generalizing x with
  | nil => simp [runSteps, netChange]
  | cons st rest ih =>
    simp only [runSteps, netChange]
    rw [ih]
    simp [applyStep, add_assoc]

/-- A zero-net step list is a catalytic cycle: the state is restored. -/
theorem runSteps_of_zero_net (steps : List (Step E nS)) (x : Fin nS → ℤ)
    (h : ∀ s, netChange steps s = 0) :
    runSteps steps x = x := by
  funext s
  rw [runSteps_apply, h s, add_zero]

/-- One balanced step preserves every element
    (the step must use the network's composition table). -/
theorem applyStep_conserves (comp : SpeciesSet E nS) (x : Fin nS → ℤ)
    (st : Step E nS) (h : st.rxn.balanced) (hcomp : st.rxn.comp = comp)
    (e : Fin E) :
    elemContent comp (applyStep x st) e = elemContent comp x e := by
  have h0 := Reaction.balanced_net_zero st.rxn h e
  rw [hcomp] at h0
  have hterm : ∀ s : Fin nS, (applyStep x st) s * (comp s e : ℤ)
      = x s * (comp s e : ℤ)
        + st.extent * (st.rxn.net s * (comp s e : ℤ)) := by
    intro s
    unfold applyStep
    ring
  unfold elemContent
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_add_distrib]
  have hz : (∑ s : Fin nS, st.extent * (st.rxn.net s * (comp s e : ℤ))) = 0 := by
    rw [← Finset.mul_sum, h0, mul_zero]
  rw [hz, add_zero]

/-- Executing any list of balanced steps preserves every element. -/
theorem runSteps_conserves (comp : SpeciesSet E nS) (x : Fin nS → ℤ)
    (steps : List (Step E nS))
    (h : ∀ st ∈ steps, st.rxn.balanced)
    (hcomp : ∀ st ∈ steps, st.rxn.comp = comp) (e : Fin E) :
    elemContent comp (runSteps steps x) e = elemContent comp x e := by
  induction steps generalizing x with
  | nil => rfl
  | cons st rest ih =>
    unfold runSteps
    exact ((ih _ (fun st' hm => h st' (by simp [hm]))
      (fun st' hm => hcomp st' (by simp [hm]))).trans
      (applyStep_conserves comp x st (h st (by simp))
        (hcomp st (by simp)) e))

end Lean4Chemistry.Foundations.ReactionNetworks
