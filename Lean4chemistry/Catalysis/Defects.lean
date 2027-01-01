/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Catalysis.SurfaceSites
import Mathlib.Tactic

/-!
# Phase 4 (continued): vacancy defects

Removing one site from a 1D chain affects only its immediate neighbors:
each neighbor loses exactly one bond, distant sites keep theirs, and
the removed site itself is gone. Defects are local.
-/

namespace Lean4Chemistry.Catalysis.Defects

open Lean4Chemistry.Catalysis.SurfaceSites

variable {N : ℕ}

/-- Adjacency in the chain: distinct sites one step apart. -/
def isNeighbor (N : ℕ) (a b : Fin N) : Prop :=
  a ≠ b ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)

instance (N : ℕ) (a b : Fin N) : Decidable (isNeighbor N a b) := by
  unfold isNeighbor
  infer_instance

/-- Coordination after removing site `w`: the site itself is gone,
    neighbors lose one bond, everything else is untouched. -/
def vacancyCoord (N : ℕ) (w i : Fin N) : ℕ :=
  if i = w then 0
  else coordination N i - (if isNeighbor N w i then 1 else 0)

/-- The removed site is gone. -/
theorem vacancy_self (N : ℕ) (w : Fin N) :
    vacancyCoord N w w = 0 := by
  simp [vacancyCoord]

/-- Non-neighbors keep their coordination. -/
theorem vacancy_far (N : ℕ) (w i : Fin N)
    (hfar : ¬ isNeighbor N w i) (hne : i ≠ w) :
    vacancyCoord N w i = coordination N i := by
  simp [vacancyCoord, hfar, hne]

/-- Neighbors lose exactly one bond. -/
theorem vacancy_neighbor (N : ℕ) (w i : Fin N)
    (h : isNeighbor N w i) :
    vacancyCoord N w i = coordination N i - 1 := by
  simp [vacancyCoord, h, Ne.symm h.1]

/-- A defect only affects its own site and its neighbors. -/
theorem vacancy_local (N : ℕ) (w i : Fin N)
    (h : vacancyCoord N w i ≠ coordination N i) :
    i = w ∨ isNeighbor N w i := by
  by_contra hc
  have h1 : i ≠ w := fun heq => hc (Or.inl heq)
  have h2 : ¬ isNeighbor N w i := fun hn => hc (Or.inr hn)
  exact h (vacancy_far N w i h2 h1)

end Lean4Chemistry.Catalysis.Defects
