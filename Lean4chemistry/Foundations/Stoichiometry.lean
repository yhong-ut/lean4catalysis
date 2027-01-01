/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Phase 1: stoichiometric conservation

Species as element-count vectors, reactions as reactant / product
multiplicities over a finite species set, balance as `S ν = 0`.

First theorems: balanced reactions conserve each element and conserve
total charge. No Physlib needed at this layer.
-/

namespace Lean4Chemistry.Foundations.Stoichiometry

open Finset

variable {E nS : ℕ}

/-- Elemental composition of one species: counts per element. -/
abbrev Composition (E : ℕ) := Fin E → ℕ

/-- Composition table for a finite species set. -/
abbrev SpeciesSet (E nS : ℕ) := Fin nS → Composition E

/-- A reaction: reactant and product multiplicities plus compositions. -/
structure Reaction (E nS : ℕ) where
  reactants : Fin nS → ℕ
  products : Fin nS → ℕ
  comp : SpeciesSet E nS

/-- Net stoichiometric coefficient `ν = P − R` as integers. -/
def Reaction.net (rxn : Reaction E nS) (s : Fin nS) : ℤ :=
  (rxn.products s : ℤ) - (rxn.reactants s : ℤ)

/-- Balance: for every element, reactant atoms equal product atoms. -/
def Reaction.balanced (rxn : Reaction E nS) : Prop :=
  ∀ e : Fin E,
    ∑ s : Fin nS, (rxn.reactants s : ℤ) * (rxn.comp s e : ℤ) =
    ∑ s : Fin nS, (rxn.products s : ℤ) * (rxn.comp s e : ℤ)

/-- Balanced reactions have zero net element vector: `S ν = 0`. -/
theorem Reaction.balanced_net_zero (rxn : Reaction E nS)
    (h : rxn.balanced) (e : Fin E) :
    ∑ s : Fin nS, rxn.net s * (rxn.comp s e : ℤ) = 0 := by
  have h0 := h e
  have hterm : ∀ s : Fin nS, rxn.net s * (rxn.comp s e : ℤ)
      = (rxn.products s : ℤ) * (rxn.comp s e : ℤ)
        - (rxn.reactants s : ℤ) * (rxn.comp s e : ℤ) := by
    intro s
    unfold net
    ring
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h0.symm

/-- Charge balance implies zero net charge. -/
theorem Reaction.charge_conserved (rxn : Reaction E nS)
    (charge : Fin nS → ℤ)
    (h : ∑ s : Fin nS, (rxn.reactants s : ℤ) * charge s =
         ∑ s : Fin nS, (rxn.products s : ℤ) * charge s) :
    ∑ s : Fin nS, rxn.net s * charge s = 0 := by
  have hterm : ∀ s : Fin nS, rxn.net s * charge s
      = (rxn.products s : ℤ) * charge s - (rxn.reactants s : ℤ) * charge s := by
    intro s
    unfold net
    ring
  rw [Finset.sum_congr rfl (fun s _ => hterm s), Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h.symm

/-- Composition table for H₂, O₂, H₂O with elements (H, O). -/
def waterComp : SpeciesSet 2 3
  | ⟨0, _⟩ => ![2, 0]
  | ⟨1, _⟩ => ![0, 2]
  | ⟨2, _⟩ => ![2, 1]

/-- `2 H₂ + O₂ → 2 H₂O`. -/
def waterFormation : Reaction 2 3 :=
  ⟨![2, 1, 0], ![0, 0, 2], waterComp⟩

/-- The water formation reaction is balanced. -/
theorem waterFormation_balanced : waterFormation.balanced := by
  unfold Reaction.balanced waterFormation waterComp
  decide

end Lean4Chemistry.Foundations.Stoichiometry
