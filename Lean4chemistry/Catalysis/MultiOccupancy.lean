/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Catalysis.Occupancy
import Lean4chemistry.Foundations.Graphs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Multispecies site occupancy

The one-count-per-site prototype is useful for hydrogen spillover.  Paper
mechanisms need several adsorbates at the same surface, so this layer indexes
occupancy by both a site and a species.  A species migration is represented
as a move on the product type, which reuses the validated conservation lemma.
-/

namespace Lean4Chemistry.Catalysis.MultiOccupancy

open Lean4Chemistry.Catalysis.SurfaceOccupancy
open Lean4Chemistry.Foundations.Graphs

variable {V A T : Type} [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A]

abbrev SiteOccupancy (V A : Type) := (V × A) → ℕ

def totalSpecies (h : SiteOccupancy V A) : ℕ :=
  ∑ p, h p

def siteLoad (h : SiteOccupancy V A) (v : V) : ℕ :=
  ∑ a, h (v, a)

def SiteBounded (capacity : V → ℕ) (h : SiteOccupancy V A) : Prop :=
  ∀ v, siteLoad h v ≤ capacity v

def moveSpecies (h : SiteOccupancy V A) (u v : V) (a : A) : SiteOccupancy V A :=
  move h (u, a) (v, a)

def LegalSpeciesMove (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A)
    (u v : V) (a : A) : Prop :=
  u ≠ v ∧ Adjacent G u v ∧ 0 < h (u, a) ∧ siteLoad h v < capacity v

theorem moveSpecies_total (h : SiteOccupancy V A) (u v : V) (a : A)
    (hne : u ≠ v) (hpos : 0 < h (u, a)) :
    totalSpecies (moveSpecies h u v a) = totalSpecies h := by
  unfold totalSpecies moveSpecies
  apply move_total
  · intro hpair
    apply hne
    exact congrArg Prod.fst hpair
  · exact hpos

theorem legal_moveSpecies_total (G : SiteGraph V T) (capacity : V → ℕ)
    (h : SiteOccupancy V A) (u v : V) (a : A)
    (hlegal : LegalSpeciesMove G capacity h u v a) :
    totalSpecies (moveSpecies h u v a) = totalSpecies h := by
  exact moveSpecies_total h u v a hlegal.1 hlegal.2.2.1

omit [Fintype V] in
theorem siteLoad_move_destination (h : SiteOccupancy V A) (u v : V) (a : A)
    (hne : u ≠ v) :
    siteLoad (moveSpecies h u v a) v = siteLoad h v + 1 := by
  have hpart : ∀ b : A,
      moveSpecies h u v a (v, b) = h (v, b) + (if b = a then (1 : ℕ) else 0) := by
    intro b
    by_cases hba : b = a
    · subst b
      simp [moveSpecies, move, Ne.symm hne]
    · simp [moveSpecies, move, Ne.symm hne, hba]
  unfold siteLoad
  rw [Finset.sum_congr rfl (fun b _ => hpart b), Finset.sum_add_distrib]
  simp

theorem legal_moveSpecies_destination_bounded
    (G : SiteGraph V T) (capacity : V → ℕ) (h : SiteOccupancy V A)
    (u v : V) (a : A) (hlegal : LegalSpeciesMove G capacity h u v a) :
    siteLoad (moveSpecies h u v a) v ≤ capacity v := by
  rw [siteLoad_move_destination h u v a hlegal.1]
  have hcap : siteLoad h v < capacity v := hlegal.2.2.2
  omega

omit [Fintype V] in
theorem siteLoad_move_source_le (h : SiteOccupancy V A) (u v : V) (a : A)
    (hne : u ≠ v) :
    siteLoad (moveSpecies h u v a) u ≤ siteLoad h u := by
  unfold siteLoad
  apply Finset.sum_le_sum
  intro b hb
  by_cases hba : b = a
  · subst b
    simp [moveSpecies, move]
  · simp [moveSpecies, move, hne, hba]

theorem legal_moveSpecies_bounded
    (G : SiteGraph V T) (capacity : V → ℕ) (h : SiteOccupancy V A)
    (u v : V) (a : A) (hbounded : SiteBounded capacity h)
    (hlegal : LegalSpeciesMove G capacity h u v a) :
    SiteBounded capacity (moveSpecies h u v a) := by
  intro x
  by_cases hxv : x = v
  · subst x
    exact legal_moveSpecies_destination_bounded G capacity h u v a hlegal
  · have hle : siteLoad (moveSpecies h u v a) x ≤ siteLoad h x := by
      by_cases hxu : x = u
      · subst x
        exact siteLoad_move_source_le h u v a hlegal.1
      · have hpart : ∀ b : A,
            moveSpecies h u v a (x, b) = h (x, b) := by
          intro b
          simp [moveSpecies, move, hxu, hxv]
        unfold siteLoad
        rw [Finset.sum_congr rfl (fun b _ => hpart b)]
    exact hle.trans (hbounded x)

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem siteLoad_nonneg (h : SiteOccupancy V A) (v : V) :
    0 ≤ siteLoad h v := Nat.zero_le _

omit [DecidableEq V] [DecidableEq A] in
theorem totalSpecies_nonneg (h : SiteOccupancy V A) :
    0 ≤ totalSpecies h := Nat.zero_le _

end Lean4Chemistry.Catalysis.MultiOccupancy
