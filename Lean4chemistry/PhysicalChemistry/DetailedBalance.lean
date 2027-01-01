/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.PhysicalChemistry.Microkinetics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Reversible microkinetics and detailed balance

A reversible mechanism has forward and reverse rates for every elementary
reaction. Detailed balance is represented as equality of those rates at a
state, and implies that the stoichiometric vector field vanishes there.
-/

namespace Lean4Chemistry.PhysicalChemistry.DetailedBalance

open Lean4Chemistry.PhysicalChemistry.Microkinetics

variable {n m : ℕ}

structure ReversibleLaw (n m : ℕ) where
  stoich : Fin m → Fin n → ℤ
  forward : Concentration n → Fin m → ℝ
  reverse : Concentration n → Fin m → ℝ

def netRate (R : ReversibleLaw n m) (c : Concentration n) (j : Fin m) : ℝ :=
  R.forward c j - R.reverse c j

def asRateLaw (R : ReversibleLaw n m) : RateLaw n m where
  stoich := R.stoich
  rate := fun c j => netRate R c j

def vectorField (R : ReversibleLaw n m) (c : Concentration n) : Concentration n :=
  fun i => Microkinetics.vectorField (asRateLaw R) c i

def DetailedBalancedAt (R : ReversibleLaw n m) (c : Concentration n) : Prop :=
  ∀ j, R.forward c j = R.reverse c j

def IsStationary (R : ReversibleLaw n m) (c : Concentration n) : Prop :=
  ∀ i, vectorField R c i = 0

theorem detailedBalance_netRate_zero (R : ReversibleLaw n m)
    (c : Concentration n) (hdb : DetailedBalancedAt R c) :
    ∀ j, netRate R c j = 0 := by
  intro j
  unfold netRate
  rw [hdb j]
  ring

theorem detailedBalance_stationary (R : ReversibleLaw n m)
    (c : Concentration n) (hdb : DetailedBalancedAt R c) :
    IsStationary R c := by
  intro i
  unfold vectorField
  apply vectorField_zero_of_zero_rates (asRateLaw R) c
  intro j
  exact detailedBalance_netRate_zero R c hdb j

theorem detailedBalance_stationary_iff_zero_net_rates
    (R : ReversibleLaw n m) (c : Concentration n) :
    DetailedBalancedAt R c → IsStationary R c := by
  intro hdb
  exact detailedBalance_stationary R c hdb

/-- Mass-action monomial for a finite reactant exponent vector. -/
noncomputable def massActionMonomial (c : Concentration n)
    (reactants : Fin n → ℕ) : ℝ :=
  ∏ i, c i ^ reactants i

theorem massActionMonomial_pos (c : Concentration n)
    (reactants : Fin n → ℕ) (hc : ∀ i, 0 < c i) :
    0 < massActionMonomial c reactants := by
  unfold massActionMonomial
  apply Finset.prod_pos
  intro i hi
  exact pow_pos (hc i) _

noncomputable def massActionRate (k : ℝ) (c : Concentration n)
    (reactants : Fin n → ℕ) : ℝ :=
  k * massActionMonomial c reactants

theorem massActionRate_pos (k : ℝ) (c : Concentration n)
    (reactants : Fin n → ℕ) (hk : 0 < k) (hc : ∀ i, 0 < c i) :
    0 < massActionRate k c reactants := by
  unfold massActionRate
  exact mul_pos hk (massActionMonomial_pos c reactants hc)

end Lean4Chemistry.PhysicalChemistry.DetailedBalance

