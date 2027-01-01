/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic

/-!
# Phase 4 (continued): barriers and energy profiles

An energy landscape assigns a real energy to each state. A step's barrier
is its climb floored at zero; a path's barrier is the worst step. A path
is feasible under a budget when every step fits.
-/

namespace Lean4Chemistry.Catalysis.Barriers

variable {S : Type}

/-- Energy landscape: assigns an energy to each state. -/
abbrev Landscape (S : Type) := S → ℝ

/-- Barrier of a single step: the climb, floored at zero. -/
def stepBarrier (E : Landscape S) (x y : S) : ℝ :=
  max 0 (E y - E x)

/-- Worst barrier along a path given as consecutive states. -/
def pathBarrier : Landscape S → List S → ℝ
  | _, [] => 0
  | _, [_] => 0
  | E, x :: y :: rest => max (stepBarrier E x y) (pathBarrier E (y :: rest))

/-- A path is feasible under budget `B` if every step fits. -/
def FeasiblePath (E : Landscape S) (B : ℝ) : List S → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => stepBarrier E x y ≤ B ∧ FeasiblePath E B (y :: rest)

/-- Barriers are never negative. -/
theorem stepBarrier_nonneg (E : Landscape S) (x y : S) :
    0 ≤ stepBarrier E x y :=
  le_max_left _ _

/-- Path barriers are never negative. -/
theorem pathBarrier_nonneg (E : Landscape S) (path : List S) :
    0 ≤ pathBarrier E path := by
  induction path with
  | nil => simp [pathBarrier]
  | cons x rest ih =>
    cases rest with
    | nil => simp [pathBarrier]
    | cons y rest2 =>
      simp only [pathBarrier]
      exact le_max_of_le_right ih

/-- A downhill step has zero barrier. -/
theorem stepBarrier_eq_zero_of_downhill (E : Landscape S) (x y : S)
    (h : E y ≤ E x) : stepBarrier E x y = 0 := by
  unfold stepBarrier
  rw [max_eq_left (sub_nonpos.mpr h)]

/-- A feasible path's worst barrier fits the budget. -/
theorem feasible_pathBarrier (E : Landscape S) (B : ℝ) (hB : 0 ≤ B)
    (path : List S) :
    FeasiblePath E B path → pathBarrier E path ≤ B := by
  induction path with
  | nil => intro _; simp only [pathBarrier]; exact hB
  | cons x rest ih =>
    cases rest with
    | nil => intro _; simp only [pathBarrier]; exact hB
    | cons y rest2 =>
      intro h
      simp only [FeasiblePath] at h
      obtain ⟨hstep, hrest⟩ := h
      simp only [pathBarrier]
      rw [max_le_iff]
      exact ⟨hstep, ih hrest⟩

/-- Feasibility persists under larger budgets. -/
theorem feasible_mono {E : Landscape S} {B₁ B₂ : ℝ} (hle : B₁ ≤ B₂)
    (path : List S) :
    FeasiblePath E B₁ path → FeasiblePath E B₂ path := by
  induction path with
  | nil => intro _; trivial
  | cons x rest ih =>
    cases rest with
    | nil => intro _; trivial
    | cons y rest2 =>
      intro h
      simp only [FeasiblePath] at h ⊢
      obtain ⟨hstep, hrest⟩ := h
      exact ⟨hstep.trans hle, ih hrest⟩

/-- A two-state hop profile, computed exactly. -/
def hopE : Fin 2 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3

example : pathBarrier hopE [⟨0, by omega⟩, ⟨1, by omega⟩] = 3 := by
  simp only [pathBarrier, stepBarrier, hopE, sub_zero]
  rw [max_eq_right (show (0 : ℝ) ≤ 3 by norm_num),
    max_eq_left (show (0 : ℝ) ≤ 3 by norm_num)]

end Lean4Chemistry.Catalysis.Barriers
