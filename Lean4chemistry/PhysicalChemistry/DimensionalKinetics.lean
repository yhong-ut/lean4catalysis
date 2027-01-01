/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.PhysicalChemistry.Kinetics
import Lean4chemistry.Foundations.Units

/-!
# Dimension-aware Arrhenius rates

The original Arrhenius API is useful for algebraic lemmas. This wrapper is
for paper-facing APIs and gives the prefactor, activation energy, gas
constant, and temperature distinct types.
-/

namespace Lean4Chemistry.PhysicalChemistry.DimensionalKinetics

open Lean4Chemistry.Foundations.Units
open Lean4Chemistry.PhysicalChemistry.Kinetics

noncomputable def arrheniusRateQ (A : Frequency) (Ea : Energy)
    (Rgas : GasConstant) (T : Temperature) : Frequency :=
  ⟨A.value * Real.exp (-Ea.value / (Rgas.value * T.value))⟩

theorem arrheniusRateQ_value (A : Frequency) (Ea : Energy)
    (Rgas : GasConstant) (T : Temperature) :
    (arrheniusRateQ A Ea Rgas T).value =
      arrheniusRate A.value Ea.value Rgas.value T.value := rfl

theorem arrheniusRateQ_nonneg (A : Frequency) (Ea : Energy)
    (Rgas : GasConstant) (T : Temperature) (hA : 0 ≤ A.value) :
    0 ≤ (arrheniusRateQ A Ea Rgas T).value := by
  rw [arrheniusRateQ_value]
  exact arrhenius_nonneg _ _ _ _ hA

theorem arrheniusRateQ_pos (A : Frequency) (Ea : Energy)
    (Rgas : GasConstant) (T : Temperature) (hA : 0 < A.value) :
    0 < (arrheniusRateQ A Ea Rgas T).value := by
  rw [arrheniusRateQ_value]
  exact arrhenius_pos _ _ _ _ hA

theorem arrheniusRateQ_zero_barrier (A : Frequency)
    (Rgas : GasConstant) (T : Temperature) :
    (arrheniusRateQ A ⟨0⟩ Rgas T).value = A.value := by
  rw [arrheniusRateQ_value, arrhenius_zero_barrier]

theorem arrheniusRateQ_mono_barrier (A : Frequency) (Ea₁ Ea₂ : Energy)
    (Rgas : GasConstant) (T : Temperature) (hA : 0 ≤ A.value)
    (hR : 0 < Rgas.value) (hT : 0 < T.value) (hEa : Ea₁.value ≤ Ea₂.value) :
    (arrheniusRateQ A Ea₂ Rgas T).value ≤
      (arrheniusRateQ A Ea₁ Rgas T).value := by
  rw [arrheniusRateQ_value, arrheniusRateQ_value]
  exact arrhenius_mono_barrier hA hR hT hEa

end Lean4Chemistry.PhysicalChemistry.DimensionalKinetics

