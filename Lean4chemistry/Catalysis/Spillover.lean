/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Phase 4 (first slice): hydrogen spillover

A catalyst is a network of sites; occupancy counts H atoms per site and
a migration moves one H from one site to another. Only the sites
involved are touched — no global enumeration is needed.

Theorem: migration conserves total hydrogen.
-/

namespace Lean4Chemistry.Catalysis.Spillover

variable {V : ℕ}

/-- Hydrogen occupancy: H count per site. -/
abbrev Occupancy (V : ℕ) := Fin V → ℕ

/-- One migration event: move a single H from `u` to `v`. -/
def migrate (h : Occupancy V) (u v : Fin V) : Occupancy V :=
  fun x => if x = u then h x - 1 else if x = v then h x + 1 else h x

/-- Away from the donor, a self-migration does nothing. -/
theorem migrate_self (h : Occupancy V) (u : Fin V) (x : Fin V) (hx : x ≠ u) :
    migrate h u u x = h x := by
  unfold migrate
  simp [hx]

/-- Migration conserves total hydrogen
    (needs a donor H and two distinct sites). -/
theorem total_migrate (h : Occupancy V) (u v : Fin V)
    (hne : u ≠ v) (hpos : 0 < h u) :
    ∑ x, migrate h u v x = ∑ x, h x := by
  have hmem : v ∈ Finset.univ.erase u :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ v⟩
  have hmu : migrate h u v u = h u - 1 := by
    unfold migrate
    simp
  have hsplit : ∀ x : Fin V, x ≠ u →
      migrate h u v x = h x + (if x = v then (1 : ℕ) else 0) := by
    intro x hxu
    unfold migrate
    by_cases hxv : x = v <;> simp [hxu, hxv, Ne.symm hne]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hmu,
    Finset.sum_congr rfl (fun x hx => hsplit x (Finset.ne_of_mem_erase hx)),
    Finset.sum_add_distrib]
  have hind : (∑ x ∈ Finset.univ.erase u, (if x = v then (1 : ℕ) else 0)) = 1 := by
    simp [hmem]
  rw [hind, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  omega

/-- Run a whole migration path in order. -/
def runPath : Occupancy V → List (Fin V × Fin V) → Occupancy V
  | h, [] => h
  | h, (u, v) :: rest => runPath (migrate h u v) rest

/-- When each step of a path is legal, the whole path is. -/
inductive ValidPath : Occupancy V → List (Fin V × Fin V) → Prop
  | nil (h) : ValidPath h []
  | cons (h u v rest) (hne : u ≠ v) (hpos : 0 < h u)
      (t : ValidPath (migrate h u v) rest) : ValidPath h ((u, v) :: rest)

/-- A valid migration path conserves total hydrogen. -/
theorem runPath_conserves (h : Occupancy V) (path : List (Fin V × Fin V))
    (hv : ValidPath h path) :
    ∑ x, runPath h path x = ∑ x, h x := by
  induction hv with
  | nil => rfl
  | cons h u v rest hne hpos t ih =>
    simp only [runPath]
    exact ih.trans (total_migrate h u v hne hpos)

end Lean4Chemistry.Catalysis.Spillover
