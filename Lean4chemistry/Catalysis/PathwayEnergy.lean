/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Catalysis.Spillover
import Lean4chemistry.Catalysis.Barriers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.MinMax
import Mathlib.Tactic

/-!
# Phase 4 (continued): pathway energetics

Site energies turn an occupancy into an energy, and a migration path
into a barrier landscape: the worst climb along the moves. A legal hop
costs exactly the site-energy difference floored at zero, and a path
whose every step fits a budget fits the budget.
-/

namespace Lean4Chemistry.Catalysis.PathwayEnergy

open Lean4Chemistry.Catalysis.Spillover
open Lean4Chemistry.Catalysis.Barriers

variable {V : ℕ}

/-- Total energy of an occupancy from per-site energies. -/
noncomputable def occupancyEnergy (eps : Fin V → ℝ) (h : Occupancy V) : ℝ :=
  ∑ v, (h v : ℝ) * eps v

/-- States visited along a move list, including the start. -/
def pathStates : Occupancy V → List (Fin V × Fin V) → List (Occupancy V)
  | h, [] => [h]
  | h, (u, v) :: rest => h :: pathStates (migrate h u v) rest

/-- A path visits one more state than it has moves. -/
theorem pathStates_length (h : Occupancy V) (path : List (Fin V × Fin V)) :
    (pathStates h path).length = path.length + 1 := by
  induction path generalizing h with
  | nil => simp [pathStates]
  | cons m rest ih =>
    obtain ⟨u, v⟩ := m
    simp only [pathStates, List.length_cons]
    rw [ih]

/-- Worst climb along a move list, threading the state. -/
noncomputable def movesBarrier (E : Landscape (Occupancy V)) :
    Occupancy V → List (Fin V × Fin V) → ℝ
  | _, [] => 0
  | s, (u, v) :: rest =>
    max (stepBarrier E s (migrate s u v)) (movesBarrier E (migrate s u v) rest)

/-- Path barriers are never negative. -/
theorem movesBarrier_nonneg (E : Landscape (Occupancy V))
    (h : Occupancy V) (moves : List (Fin V × Fin V)) :
    0 ≤ movesBarrier E h moves := by
  induction moves generalizing h with
  | nil => simp [movesBarrier]
  | cons m rest ih =>
    obtain ⟨u, v⟩ := m
    simp only [movesBarrier]
    exact le_max_of_le_right (ih _)

/-- A move list is feasible when every step fits the budget. -/
def MovesFeasible (E : Landscape (Occupancy V)) (B : ℝ) :
    Occupancy V → List (Fin V × Fin V) → Prop
  | _, [] => True
  | h, (u, v) :: rest =>
    stepBarrier E h (migrate h u v) ≤ B
      ∧ MovesFeasible E B (migrate h u v) rest

/-- A feasible move list fits its budget. -/
theorem movesBarrier_feasible (E : Landscape (Occupancy V)) (B : ℝ)
    (hB : 0 ≤ B) (h : Occupancy V) (moves : List (Fin V × Fin V)) :
    MovesFeasible E B h moves → movesBarrier E h moves ≤ B := by
  induction moves generalizing h with
  | nil => intro _; simp only [movesBarrier]; exact hB
  | cons m rest ih =>
    obtain ⟨u, v⟩ := m
    intro hmf
    simp only [MovesFeasible] at hmf
    obtain ⟨hstep, hrest⟩ := hmf
    simp only [movesBarrier]
    rw [max_le_iff]
    exact ⟨hstep, ih _ hrest⟩

/-- Hopping changes energy by exactly the site-energy difference. -/
theorem occupancyEnergy_migrate (eps : Fin V → ℝ) (h : Occupancy V)
    (u v : Fin V) (hne : u ≠ v) (hpos : 0 < h u) :
    occupancyEnergy eps (migrate h u v) - occupancyEnergy eps h
      = eps v - eps u := by
  have hmem : v ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ v⟩
  have h1u : migrate h u v u = h u - 1 := by
    unfold migrate
    simp
  have h1v : migrate h u v v = h v + 1 := by
    unfold migrate
    simp [Ne.symm hne]
  have hDu : ((migrate h u v u : ℕ) : ℝ) - (h u : ℝ) = -1 := by
    rw [h1u, Nat.cast_sub hpos]
    ring
  have hDv : ((migrate h u v v : ℕ) : ℝ) - (h v : ℝ) = 1 := by
    rw [h1v, Nat.cast_add_one]
    ring
  have hDx : ∀ x : Fin V, x ≠ u → x ≠ v →
      ((migrate h u v x : ℕ) : ℝ) - (h x : ℝ) = 0 := by
    intro x hxu hxv
    have h1 : migrate h u v x = h x := by
      unfold migrate
      simp [hxu, hxv]
    rw [h1, sub_self]
  have hF : ∀ x : Fin V, ((migrate h u v x : ℕ) : ℝ) * eps x
        - (h x : ℝ) * eps x
      = (((migrate h u v x : ℕ) : ℝ) - (h x : ℝ)) * eps x := by
    intro x
    ring
  have hDsplit : ∀ x ∈ Finset.univ.erase u,
      (((migrate h u v x : ℕ) : ℝ) - (h x : ℝ)) * eps x
        = (if x = v then eps x else 0) := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv
      rw [hDv, one_mul]
      simp
    · have hxu : x ≠ u := Finset.ne_of_mem_erase hx
      simp only [ite_eq_right hxv]
      rw [hDx x hxu hxv, zero_mul]
  have hErase : (∑ x ∈ Finset.univ.erase u, (if x = v then eps x else 0))
      = eps v := by
    rw [Finset.sum_ite_eq' _ v _]
    simp [hmem]
  unfold occupancyEnergy
  rw [← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun x _ => hF x),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    show ((migrate h u v u : ℕ) : ℝ) - (h u : ℝ) = -1 from hDu,
    Finset.sum_congr rfl (fun x hx => hDsplit x hx), hErase]
  ring

/-- One legal hop costs the site-energy climb floored at zero. -/
theorem migrationBarrier_single (eps : Fin V → ℝ) (h : Occupancy V)
    (u v : Fin V) (hne : u ≠ v) (hpos : 0 < h u) :
    movesBarrier (occupancyEnergy eps) h [(u, v)]
      = max 0 (eps v - eps u) := by
  have hdiff := occupancyEnergy_migrate eps h u v hne hpos
  simp only [movesBarrier, stepBarrier]
  rw [hdiff]
  exact max_eq_left (le_max_left _ _)

end Lean4Chemistry.Catalysis.PathwayEnergy
