/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Phase 2 (continued): finite statistical mechanics

A finite system with energies `E` at inverse temperature `β`: partition
function, Boltzmann weights (summing to one), ensemble averages, and
the free-energy inversion `Z = exp(−βF)`.
-/

namespace Lean4Chemistry.PhysicalChemistry.StatisticalMechanics

variable {n : ℕ}

/-- Partition function `Z = Σ e^(−βE)`. -/
noncomputable def partitionFn (E : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ i, Real.exp (-β * E i)

/-- The partition function is positive (needs at least one state). -/
theorem partitionFn_pos (E : Fin n → ℝ) (β : ℝ) (hn : 0 < n) :
    0 < partitionFn E β := by
  unfold partitionFn
  apply Finset.sum_pos (fun i _ => Real.exp_pos _)
  exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Boltzmann weight of one state. -/
noncomputable def boltzmannWeight (E : Fin n → ℝ) (β : ℝ) (i : Fin n) : ℝ :=
  Real.exp (-β * E i) / partitionFn E β

/-- Boltzmann weights are nonnegative. -/
theorem boltzmannWeight_nonneg (E : Fin n → ℝ) (β : ℝ) (hn : 0 < n)
    (i : Fin n) : 0 ≤ boltzmannWeight E β i := by
  unfold boltzmannWeight
  exact div_nonneg (Real.exp_pos _).le (partitionFn_pos E β hn).le

/-- Boltzmann weights sum to one. -/
theorem boltzmann_sum_eq_one (E : Fin n → ℝ) (β : ℝ) (hn : 0 < n) :
    ∑ i, boltzmannWeight E β i = 1 := by
  have hZ : partitionFn E β ≠ 0 := ne_of_gt (partitionFn_pos E β hn)
  unfold boltzmannWeight
  rw [← Finset.sum_div]
  change partitionFn E β / partitionFn E β = 1
  exact div_self hZ

/-- Ensemble average of an observable. -/
noncomputable def ensembleAvg (E : Fin n → ℝ) (β : ℝ) (A : Fin n → ℝ) : ℝ :=
  ∑ i, boltzmannWeight E β i * A i

/-- The average of a constant is that constant. -/
theorem ensembleAvg_const (E : Fin n → ℝ) (β : ℝ) (hn : 0 < n) (c : ℝ) :
    ensembleAvg E β (fun _ => c) = c := by
  unfold ensembleAvg
  rw [← Finset.sum_mul, boltzmann_sum_eq_one E β hn, one_mul]

/-- Helmholtz free energy `F = −(1/β) log Z`. -/
noncomputable def freeEnergy (β Z : ℝ) : ℝ :=
  -(1 / β) * Real.log Z

/-- Inverting the definition recovers `Z = exp(−βF)`. -/
theorem exp_neg_mul_freeEnergy (β Z : ℝ) (hβ : 0 < β) (hZ : 0 < Z) :
    Real.exp (-β * freeEnergy β Z) = Z := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have h1 : β * (1 / β) = 1 := mul_one_div_cancel hβ0
  have heq : -β * (-(1 / β) * Real.log Z) = Real.log Z := by
    linear_combination (Real.log Z) * h1
  unfold freeEnergy
  rw [heq, Real.exp_log hZ]

end Lean4Chemistry.PhysicalChemistry.StatisticalMechanics
