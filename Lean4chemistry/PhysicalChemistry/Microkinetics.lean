/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# State-dependent microkinetic rate laws

A microkinetic model assigns a rate to each elementary reaction as a
function of the current concentration or coverage state. The vector field is
the stoichiometric sum of those rates. This layer is independent of ODE
existence theory but exposes the invariants that an ODE solver must preserve.
-/

namespace Lean4Chemistry.PhysicalChemistry.Microkinetics

variable {n m : ℕ}

abbrev Concentration (n : ℕ) := Fin n → ℝ

structure RateLaw (n m : ℕ) where
  stoich : Fin m → Fin n → ℤ
  rate : Concentration n → Fin m → ℝ

def vectorField (R : RateLaw n m) (c : Concentration n) (i : Fin n) : ℝ :=
  ∑ j, (R.stoich j i : ℝ) * R.rate c j

/-- Componentwise nonnegativity of a concentration or coverage state. -/
def NonnegativeState (c : Concentration n) : Prop :=
  ∀ i, 0 ≤ c i

/-- An explicit Euler step for a vector field.

This is a discrete adapter. It does not assert existence or uniqueness of an
ODE solution.
-/
def eulerStep (R : RateLaw n m) (dt : ℝ) (c : Concentration n) :
    Concentration n :=
  fun i => c i + dt * vectorField R c i

/-- A differentiable trajectory satisfying a microkinetic ODE pointwise.

This structure is an interface for a supplied trajectory. It does not prove
that a trajectory exists or is unique for a given rate law.
-/
structure ODESolution (R : RateLaw n m) where
  state : ℝ → Concentration n
  initialTime : ℝ
  initialState : Concentration n
  initial_condition : state initialTime = initialState
  derivative : ∀ t i,
    HasDerivAt (fun τ => state τ i) (vectorField R (state t) i) t

def ODESolution.isNonnegative
    (solution : ODESolution (n := n) (m := m) R) : Prop :=
  ∀ t, NonnegativeState (solution.state t)

def ODESolution.hasConservedDerivative
    (solution : ODESolution (n := n) (m := m) R) (weight : Fin n → ℝ) : Prop :=
  ∀ t, ∑ i, weight i * vectorField R (solution.state t) i = 0

/-- A linear lower bound on every component of a vector field. -/
def DecayBound (R : RateLaw n m) (bound : ℝ) : Prop :=
  ∀ c i, -bound * c i ≤ vectorField R c i

theorem eulerStep_nonnegative_of_decayBound
    (R : RateLaw n m) (c : Concentration n) (dt bound : ℝ)
    (hc : NonnegativeState c) (hdt : 0 ≤ dt)
    (hstep : dt * bound ≤ 1) (hdecay : DecayBound R bound) :
    NonnegativeState (eulerStep R dt c) := by
  intro i
  have hcoef : 0 ≤ 1 - dt * bound := by linarith
  have hprod : 0 ≤ (1 - dt * bound) * c i :=
    mul_nonneg hcoef (hc i)
  have hmul : dt * (-bound * c i) ≤ dt * vectorField R c i :=
    mul_le_mul_of_nonneg_left (hdecay c i) hdt
  unfold eulerStep
  calc
    0 ≤ (1 - dt * bound) * c i := hprod
    _ = c i + dt * (-bound * c i) := by ring
    _ ≤ c i + dt * vectorField R c i := by
      simpa [add_comm] using add_le_add_left hmul (c i)

def zeroRateState (R : RateLaw n m) (c : Concentration n) : Prop :=
  ∀ j, R.rate c j = 0

theorem vectorField_zero_of_zero_rates (R : RateLaw n m) (c : Concentration n)
    (hzero : zeroRateState R c) :
    ∀ i, vectorField R c i = 0 := by
  intro i
  unfold vectorField
  apply Finset.sum_eq_zero
  intro j _
  simp [hzero j]

/-- A linear quantity is conserved when its coefficient vector annihilates
    every reaction stoichiometric vector. -/
def IsConserved (R : RateLaw n m) (weight : Fin n → ℝ) : Prop :=
  ∀ j, ∑ i, weight i * (R.stoich j i : ℝ) = 0

theorem vectorField_conserved (R : RateLaw n m) (c : Concentration n)
    (weight : Fin n → ℝ) (hcon : IsConserved R weight) :
    ∑ i, weight i * vectorField R c i = 0 := by
  unfold IsConserved at hcon
  unfold vectorField
  calc
    (∑ i, weight i * ∑ j, (R.stoich j i : ℝ) * R.rate c j) =
        ∑ i, ∑ j, weight i * ((R.stoich j i : ℝ) * R.rate c j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, weight i * ((R.stoich j i : ℝ) * R.rate c j) := by
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have h := hcon j
      calc
        ∑ i, weight i * ((R.stoich j i : ℝ) * R.rate c j) =
            R.rate c j * ∑ i, weight i * (R.stoich j i : ℝ) := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using
                (Finset.mul_sum (Finset.univ : Finset (Fin n))
                  (fun i => weight i * (R.stoich j i : ℝ)) (R.rate c j)).symm
        _ = 0 := by rw [h, mul_zero]

theorem ODESolution.hasConservedDerivative_of_isConserved
    (solution : ODESolution (n := n) (m := m) R) (weight : Fin n → ℝ)
    (hcon : IsConserved R weight) :
    solution.hasConservedDerivative weight := by
  intro t
  exact vectorField_conserved R (solution.state t) weight hcon

theorem ODESolution.invariant_hasDerivAt
    (solution : ODESolution (n := n) (m := m) R) (weight : Fin n → ℝ)
    (hcon : IsConserved R weight) (t : ℝ) :
    HasDerivAt
      (fun τ => ∑ i, weight i * solution.state τ i) 0 t := by
  have hcomponents : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun τ => weight i * solution.state τ i)
        (weight i * vectorField R (solution.state t) i) t := by
    intro i _
    exact (solution.derivative t i).const_mul (weight i)
  have hsum := HasDerivAt.sum hcomponents
  convert hsum using 1
  · funext τ
    simp only [Finset.sum_apply]
  · exact (vectorField_conserved R (solution.state t) weight hcon).symm

theorem ODESolution.invariant_constant_of_isConserved
    (solution : ODESolution (n := n) (m := m) R) (weight : Fin n → ℝ)
    (hcon : IsConserved R weight) (t : ℝ) :
    (∑ i, weight i * solution.state t i) =
      ∑ i, weight i * solution.initialState i := by
  have hdiff : Differentiable ℝ (fun τ => ∑ i, weight i * solution.state τ i) := by
    intro τ
    exact (solution.invariant_hasDerivAt weight hcon τ).differentiableAt
  have hderiv : ∀ τ, deriv (fun x => ∑ i, weight i * solution.state x i) τ = 0 := by
    intro τ
    exact (solution.invariant_hasDerivAt weight hcon τ).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv t solution.initialTime
  simpa [solution.initial_condition] using hconst

theorem vectorField_conserved_of_zero_weight (R : RateLaw n m) (c : Concentration n) :
    ∑ i, (0 : ℝ) * vectorField R c i = 0 := by simp

end Lean4Chemistry.PhysicalChemistry.Microkinetics

