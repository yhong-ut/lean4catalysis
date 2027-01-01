/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Catalysis.Barriers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Phase 2 (continued): Arrhenius kinetics from barriers

A step's rate follows Arrhenius: `k = A * exp(−Ea / (Rgas * T))`, with
the activation energy read off the landscape barrier layer. Higher
barrier means slower rate; a downhill step runs at the prefactor.
-/

namespace Lean4Chemistry.PhysicalChemistry.Kinetics

open Lean4Chemistry.Catalysis.Barriers

variable {S : Type}

/-- Arrhenius rate: `k = A * exp(−Ea / (Rgas * T))`. -/
noncomputable def arrheniusRate (A Ea Rgas T : ℝ) : ℝ :=
  A * Real.exp (-Ea / (Rgas * T))

/-- Rates are nonnegative for a nonnegative prefactor. -/
theorem arrhenius_nonneg (A Ea Rgas T : ℝ) (hA : 0 ≤ A) :
    0 ≤ arrheniusRate A Ea Rgas T := by
  unfold arrheniusRate
  exact mul_nonneg hA (Real.exp_nonneg _)

theorem arrhenius_pos (A Ea Rgas T : ℝ) (hA : 0 < A) :
    0 < arrheniusRate A Ea Rgas T := by
  unfold arrheniusRate
  exact mul_pos hA (Real.exp_pos _)

/-- Higher barrier means slower rate (at positive `A, Rgas, T`). -/
theorem arrhenius_mono_barrier {A Rgas T Ea1 Ea2 : ℝ}
    (hA : 0 ≤ A) (hR : 0 < Rgas) (hT : 0 < T) (h : Ea1 ≤ Ea2) :
    arrheniusRate A Ea2 Rgas T ≤ arrheniusRate A Ea1 Rgas T := by
  unfold arrheniusRate
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg h) (mul_nonneg hR.le hT.le)

/-- Zero barrier recovers the prefactor. -/
theorem arrhenius_zero_barrier (A Rgas T : ℝ) :
    arrheniusRate A 0 Rgas T = A := by
  unfold arrheniusRate
  simp

/-- Rate of an elementary step from its landscape barrier. -/
noncomputable def stepRate (A Rgas T : ℝ) (E : Landscape S) (x y : S) : ℝ :=
  arrheniusRate A (stepBarrier E x y) Rgas T

/-- A downhill step runs at the prefactor rate. -/
theorem stepRate_downhill (A Rgas T : ℝ) (E : Landscape S) (x y : S)
    (h : E y ≤ E x) : stepRate A Rgas T E x y = A := by
  unfold stepRate
  rw [stepBarrier_eq_zero_of_downhill E x y h]
  exact arrhenius_zero_barrier A Rgas T

end Lean4Chemistry.PhysicalChemistry.Kinetics
