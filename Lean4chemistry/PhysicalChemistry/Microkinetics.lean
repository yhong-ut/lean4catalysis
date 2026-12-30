import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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

theorem vectorField_conserved_of_zero_weight (R : RateLaw n m) (c : Concentration n) :
    ∑ i, (0 : ℝ) * vectorField R c i = 0 := by simp

end Lean4Chemistry.PhysicalChemistry.Microkinetics

