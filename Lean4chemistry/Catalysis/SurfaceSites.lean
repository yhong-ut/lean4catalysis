/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Tactic

/-!
# Phase 4 (continued): crystal sites and coordination

A one-dimensional crystal slab: `N` sites with a sublattice type of
period `p`, and a coordination number counting in-range neighbors.
Periodicity makes translated sites equivalent; endpoints have lower
coordination, which is exactly what marks a surface site.
-/

namespace Lean4Chemistry.Catalysis.SurfaceSites

variable {N p : ℕ} (hp : 0 < p)

/-- Sublattice (site-type) index from 1D periodicity. -/
def siteType : Fin N → Fin p :=
  fun i => ⟨i.val % p, Nat.mod_lt _ hp⟩

/-- Sites a full period apart share their type: translational symmetry. -/
theorem siteType_add_period (i j : Fin N) (h : i.val + p = j.val) :
    siteType hp i = siteType hp j := by
  unfold siteType
  apply Fin.ext
  change i.val % p = j.val % p
  rw [← h, Nat.add_mod_right]

/-- Coordination number: in-range neighbors to the left and right. -/
def coordination (N : ℕ) (i : Fin N) : ℕ :=
  (if 0 < i.val then 1 else 0) + (if i.val + 1 < N then 1 else 0)

/-- No site has more than two neighbors in a chain. -/
theorem coordination_le_two (N : ℕ) (i : Fin N) :
    coordination N i ≤ 2 := by
  unfold coordination
  split_ifs <;> omega

/-- The left endpoint has exactly one neighbor. -/
theorem coordination_endpoint_left (N : ℕ) (hN : 2 ≤ N) :
    coordination N ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ 1) hN⟩ = 1 := by
  have h1 : ¬ (0 : ℕ) < 0 := lt_irrefl _
  have h2 : (0 : ℕ) + 1 < N := by omega
  unfold coordination
  simp only [ite_eq_right h1, ite_eq_left h2, zero_add]

/-- The right endpoint has exactly one neighbor. -/
theorem coordination_endpoint_right (N : ℕ) (hN : 2 ≤ N) :
    coordination N ⟨N - 1, Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hN)
      (Nat.zero_lt_succ 0)⟩ = 1 := by
  have h1 : (0 : ℕ) < N - 1 := by omega
  have h2 : ¬ N - 1 + 1 < N := by omega
  unfold coordination
  simp only [ite_eq_left h1, ite_eq_right h2, add_zero]

/-- Interior sites have two neighbors. -/
theorem coordination_interior (N : ℕ) (i : Fin N)
    (hi : 0 < i.val) (hj : i.val + 1 < N) :
    coordination N i = 2 := by
  unfold coordination
  split_ifs
  omega

/-- Surface sites are the under-coordinated ones. -/
def isSurfaceSite (N : ℕ) (i : Fin N) : Prop :=
  coordination N i < 2

/-- Endpoints are surface sites. -/
theorem endpoint_left_is_surface (N : ℕ) (hN : 2 ≤ N) :
    isSurfaceSite N ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ 1) hN⟩ := by
  unfold isSurfaceSite
  rw [coordination_endpoint_left N hN]
  exact one_lt_two

/-- Interior sites are not surface sites. -/
theorem interior_not_surface (N : ℕ) (i : Fin N)
    (hi : 0 < i.val) (hj : i.val + 1 < N) :
    ¬ isSurfaceSite N i := by
  unfold isSurfaceSite
  rw [coordination_interior N i hi hj]
  omega

end Lean4Chemistry.Catalysis.SurfaceSites
