/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Foundations.ReactionNetworks
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Phase 2 (starter): Gibbs energy and equilibrium

At fixed temperature and pressure, chemistry runs downhill in Gibbs
energy. Two pieces:

1. Equilibrium as global Gibbs minimizer: a spontaneous drop rules out
   equilibrium, and all equilibria share one Gibbs value.
2. Gibbs as a state function over reaction networks: firing a step
   changes state Gibbs by exactly the step's Gibbs energy, so a whole
   path's change is the sum of its steps — independent of how the path
   is cut up.
-/

namespace Lean4Chemistry.PhysicalChemistry.Thermodynamics

open Lean4Chemistry.Foundations.Stoichiometry
open Lean4Chemistry.Foundations.ReactionNetworks

variable {E nS : ℕ}

/-- Equilibrium at fixed `T, P`: a global minimizer of Gibbs energy. -/
def IsEquilibrium (G : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ∀ ξ', G ξ ≤ G ξ'

/-- A spontaneous drop rules out equilibrium at the start. -/
theorem spontaneous_not_equilibrium {G : ℝ → ℝ} {a b : ℝ}
    (h : G b < G a) : ¬ IsEquilibrium G a :=
  fun heq => lt_irrefl _ (lt_of_lt_of_le h (heq b))

/-- All equilibria share one Gibbs value. -/
theorem equilibrium_gibbs_eq {G : ℝ → ℝ} {a b : ℝ}
    (ha : IsEquilibrium G a) (hb : IsEquilibrium G b) :
    G a = G b :=
  le_antisymm (ha b) (hb a)

/-- Gibbs energy of a composition state, linear in amounts. -/
def gibbsOfState (Gf : Fin nS → ℝ) (x : Fin nS → ℤ) : ℝ :=
  ∑ s, (x s : ℝ) * Gf s

/-- Gibbs change of firing one step with its extent. -/
def stepGibbs (Gf : Fin nS → ℝ) (st : Step E nS) : ℝ :=
  (st.extent : ℝ) * ∑ s, (st.rxn.net s : ℝ) * Gf s

/-- Firing one step changes state Gibbs by exactly the step Gibbs. -/
theorem gibbs_applyStep (Gf : Fin nS → ℝ) (x : Fin nS → ℤ) (st : Step E nS) :
    gibbsOfState Gf (applyStep x st) - gibbsOfState Gf x
      = stepGibbs Gf st := by
  have hterm : ∀ s : Fin nS, ((applyStep x st s : ℤ) : ℝ) * Gf s
      = (x s : ℝ) * Gf s
        + (st.extent : ℝ) * ((st.rxn.net s : ℝ) * Gf s) := by
    intro s
    unfold applyStep
    push_cast
    ring
  unfold gibbsOfState stepGibbs
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_add_distrib,
    add_sub_cancel_left, ← Finset.mul_sum]

/-- Total Gibbs change of a step list. -/
def pathGibbs (Gf : Fin nS → ℝ) : List (Step E nS) → ℝ
  | [] => 0
  | st :: rest => stepGibbs Gf st + pathGibbs Gf rest

/-- Path Gibbs change is the sum of its steps: `G` is a state function. -/
theorem gibbs_runSteps (Gf : Fin nS → ℝ) (x : Fin nS → ℤ)
    (steps : List (Step E nS)) :
    gibbsOfState Gf (runSteps steps x) - gibbsOfState Gf x
      = pathGibbs Gf steps := by
  induction steps generalizing x with
  | nil => simp only [runSteps, pathGibbs, sub_self]
  | cons st rest ih =>
    simp only [runSteps, pathGibbs]
    have h1 := ih (applyStep x st)
    have h2 := gibbs_applyStep Gf x st
    linarith

end Lean4Chemistry.PhysicalChemistry.Thermodynamics
