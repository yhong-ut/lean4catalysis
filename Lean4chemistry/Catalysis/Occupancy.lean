/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Foundations.Graphs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Validated surface occupancies

An occupancy is a nonnegative count at each site.  Capacity and transition
legality are explicit, so a legal migration cannot silently underflow a
natural-number count or overfill its destination.
-/

namespace Lean4Chemistry.Catalysis.SurfaceOccupancy

open Lean4Chemistry.Foundations.Graphs

variable {V T : Type} [Fintype V] [DecidableEq V]

abbrev Occupancy (V : Type) := V → ℕ

def total (h : Occupancy V) : ℕ :=
  ∑ v, h v

def Bounded (capacity : V → ℕ) (h : Occupancy V) : Prop :=
  ∀ v, h v ≤ capacity v

def move (h : Occupancy V) (u v : V) : Occupancy V :=
  fun x => if x = u then h x - 1 else if x = v then h x + 1 else h x

def LegalMove (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) (u v : V) : Prop :=
  u ≠ v ∧ Adjacent G u v ∧ 0 < h u ∧ h v < capacity v

theorem move_total (h : Occupancy V) (u v : V)
    (hne : u ≠ v) (hpos : 0 < h u) :
    total (move h u v) = total h := by
  have hmem : v ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ v⟩
  have hmu : move h u v u = h u - 1 := by
    simp [move]
  have hsplit : ∀ x : V, x ≠ u →
      move h u v x = h x + (if x = v then (1 : ℕ) else 0) := by
    intro x hxu
    unfold move
    by_cases hxv : x = v <;> simp [hxu, hxv, Ne.symm hne]
  unfold total
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hmu,
    Finset.sum_congr rfl (fun x hx => hsplit x (Finset.ne_of_mem_erase hx)),
    Finset.sum_add_distrib]
  have hind : (∑ x ∈ Finset.univ.erase u, (if x = v then (1 : ℕ) else 0)) = 1 := by
    simp [hmem]
  rw [hind, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  omega

theorem move_bounded (capacity : V → ℕ) (h : Occupancy V)
    (u v : V) (hb : Bounded capacity h) (hlegal : LegalMove G capacity h u v) :
    Bounded capacity (move h u v) := by
  intro x
  rcases hlegal with ⟨hne, _, hpos, hcap⟩
  by_cases hxu : x = u
  · subst x
    change (if u = u then h u - 1 else if u = v then h u + 1 else h u)
      ≤ capacity u
    simp only [eq_self, ite_true]
    exact (Nat.sub_le _ _).trans (hb u)
  · by_cases hxv : x = v
    · subst x
      change (if v = u then h v - 1 else if v = v then h v + 1 else h v)
        ≤ capacity v
      simp only [Ne.symm hne, eq_self, ite_false, ite_true]
      omega
    · simpa only [move, hxu, hxv, ite_false] using hb x

theorem legal_move_preserves_total (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) (u v : V) (hlegal : LegalMove G capacity h u v) :
    total (move h u v) = total h := by
  exact move_total h u v hlegal.1 hlegal.2.2.1

theorem legal_move_preserves_bounded (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) (u v : V) (hb : Bounded capacity h)
    (hlegal : LegalMove G capacity h u v) :
    Bounded capacity (move h u v) := by
  exact move_bounded capacity h u v hb hlegal

end Lean4Chemistry.Catalysis.SurfaceOccupancy
