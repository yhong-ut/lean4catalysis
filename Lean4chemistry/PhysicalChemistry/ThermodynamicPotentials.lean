/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Thermodynamic potentials

This layer keeps the sign conventions explicit.  At fixed temperature and
pressure the Gibbs potential is `G = U + P V - T S`.  The elementary
monotonicity results below formalize the usual entropy and pressure-volume
criteria without assuming differentiability.
-/

namespace Lean4Chemistry.PhysicalChemistry.ThermodynamicPotentials

variable {n : ℕ}

/-- Gibbs free energy in the `U + P V - T S` convention. -/
def gibbs (U T S P V : ℝ) : ℝ := U + P * V - T * S

theorem gibbs_entropy_difference (U T P V S₁ S₂ : ℝ) :
    gibbs U T S₂ P V - gibbs U T S₁ P V = -T * (S₂ - S₁) := by
  unfold gibbs
  ring

theorem gibbs_nonincreasing_entropy (U T P V S₁ S₂ : ℝ)
    (hT : 0 ≤ T) (hS : S₁ ≤ S₂) :
    gibbs U T S₂ P V ≤ gibbs U T S₁ P V := by
  rw [← sub_nonpos]
  rw [gibbs_entropy_difference]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hT) (sub_nonneg.mpr hS)

theorem gibbs_pressure_difference (U T S P V₁ V₂ : ℝ) :
    gibbs U T S P V₂ - gibbs U T S P V₁ = P * (V₂ - V₁) := by
  unfold gibbs
  ring

theorem gibbs_nondec_pressure_volume (U T S P V₁ V₂ : ℝ)
    (hP : 0 ≤ P) (hV : V₁ ≤ V₂) :
    gibbs U T S P V₁ ≤ gibbs U T S P V₂ := by
  rw [← sub_nonneg]
  rw [gibbs_pressure_difference]
  exact mul_nonneg hP (sub_nonneg.mpr hV)

/-- Chemical-potential contribution `Σ μᵢ nᵢ`. -/
def chemicalContribution (μ : Fin n → ℝ) (amount : Fin n → ℝ) : ℝ :=
  ∑ i, μ i * amount i

theorem chemicalContribution_zero (μ : Fin n → ℝ) :
    chemicalContribution μ (fun _ => 0) = 0 := by
  unfold chemicalContribution
  simp

end Lean4Chemistry.PhysicalChemistry.ThermodynamicPotentials
