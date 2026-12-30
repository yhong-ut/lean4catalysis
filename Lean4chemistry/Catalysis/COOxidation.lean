import Lean4chemistry.PhysicalChemistry.Kinetics
import Lean4chemistry.Catalysis.ElementarySteps
import Mathlib.Tactic

/-!
# CO oxidation case study

This is a deliberately small paper adapter. It models the surface reaction
CO* + O* -> CO₂* by counts of the three adsorbates and proves the elemental
invariants that a microkinetic paper may rely on.
-/

namespace Lean4Chemistry.Catalysis.COOxidation

open Lean4Chemistry.PhysicalChemistry.Kinetics
open Lean4Chemistry.Catalysis.ElementarySteps

structure State where
  co : ℕ
  oxygen : ℕ
  co2 : ℕ

def carbonAtoms (s : State) : ℕ :=
  s.co + s.co2

def oxygenAtoms (s : State) : ℕ :=
  s.co + s.oxygen + 2 * s.co2

def occupiedSites (s : State) : ℕ :=
  s.co + s.oxygen + s.co2

structure AtomInvariant where
  carbon : ℕ
  oxygen : ℕ

def atomInvariant (s : State) : AtomInvariant :=
  { carbon := carbonAtoms s
    oxygen := oxygenAtoms s }

def canReact (s : State) : Prop :=
  0 < s.co ∧ 0 < s.oxygen

def react (s : State) : State :=
  { co := s.co - 1
    oxygen := s.oxygen - 1
    co2 := s.co2 + 1 }

theorem carbon_conserved (s : State) (h : canReact s) :
    carbonAtoms (react s) = carbonAtoms s := by
  simp [carbonAtoms, react]
  unfold canReact at h
  have hco : 1 ≤ s.co := by omega
  have ho : 1 ≤ s.oxygen := by omega
  have hc_eq : s.co - 1 + 1 = s.co := Nat.sub_add_cancel hco
  have ho_eq : s.oxygen - 1 + 1 = s.oxygen := Nat.sub_add_cancel ho
  omega

theorem oxygen_conserved (s : State) (h : canReact s) :
    oxygenAtoms (react s) = oxygenAtoms s := by
  unfold canReact at h
  have hco : 1 ≤ s.co := by omega
  have ho : 1 ≤ s.oxygen := by omega
  unfold oxygenAtoms react
  have halg : s.co - 1 + (s.oxygen - 1) + 2 * (s.co2 + 1) =
      (s.co - 1 + 1) + (s.oxygen - 1 + 1) + 2 * s.co2 := by ring
  rw [halg, Nat.sub_add_cancel hco, Nat.sub_add_cancel ho]

theorem atomInvariant_conserved (s : State) (h : canReact s) :
    atomInvariant (react s) = atomInvariant s := by
  unfold atomInvariant
  rw [carbon_conserved s h, oxygen_conserved s h]

def reactionStep : InvariantStep State AtomInvariant atomInvariant where
  legal := canReact
  next := react
  preserve := atomInvariant_conserved

theorem occupiedSites_decreases (s : State) (h : canReact s) :
    occupiedSites (react s) + 1 = occupiedSites s := by
  unfold canReact at h
  have hco : 1 ≤ s.co := by omega
  have ho : 1 ≤ s.oxygen := by omega
  unfold occupiedSites react
  have halg : (s.co - 1) + (s.oxygen - 1) + (s.co2 + 1) + 1 =
      (s.co - 1 + 1) + (s.oxygen - 1 + 1) + s.co2 := by ring
  rw [halg, Nat.sub_add_cancel hco, Nat.sub_add_cancel ho]

theorem react_co_nonnegative (s : State) (_h : canReact s) :
    (react s).co ≤ s.co := by
  simp [react]

theorem react_oxygen_nonnegative (s : State) (_h : canReact s) :
    (react s).oxygen ≤ s.oxygen := by
  simp [react]

/- A simple mass-action factor times an Arrhenius prefactor. -/
noncomputable def rate (A Ea Rgas T : ℝ) (s : State) : ℝ :=
  arrheniusRate A Ea Rgas T * (s.co : ℝ) * (s.oxygen : ℝ)

theorem rate_nonneg (A Ea Rgas T : ℝ) (s : State) (hA : 0 ≤ A) :
    0 ≤ rate A Ea Rgas T s := by
  unfold rate
  exact mul_nonneg (mul_nonneg (arrhenius_nonneg A Ea Rgas T hA)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem rate_pos (A Ea Rgas T : ℝ) (s : State)
    (hA : 0 < A) (hstate : canReact s) :
    0 < rate A Ea Rgas T s := by
  unfold rate
  exact mul_pos (mul_pos (arrhenius_pos A Ea Rgas T hA)
    (Nat.cast_pos.mpr hstate.1)) (Nat.cast_pos.mpr hstate.2)

theorem rate_mono_barrier (A Rgas T Ea₁ Ea₂ : ℝ) (s : State)
    (hA : 0 ≤ A) (hR : 0 < Rgas) (hT : 0 < T) (hEa : Ea₁ ≤ Ea₂) :
    rate A Ea₂ Rgas T s ≤ rate A Ea₁ Rgas T s := by
  have har : arrheniusRate A Ea₂ Rgas T ≤ arrheniusRate A Ea₁ Rgas T :=
    arrhenius_mono_barrier hA hR hT hEa
  have hfactor : 0 ≤ (s.co : ℝ) * (s.oxygen : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold rate
  calc
    arrheniusRate A Ea₂ Rgas T * (s.co : ℝ) * (s.oxygen : ℝ) =
        arrheniusRate A Ea₂ Rgas T * ((s.co : ℝ) * (s.oxygen : ℝ)) := by ring
    _ ≤ arrheniusRate A Ea₁ Rgas T * ((s.co : ℝ) * (s.oxygen : ℝ)) :=
      mul_le_mul_of_nonneg_right har hfactor
    _ = arrheniusRate A Ea₁ Rgas T * (s.co : ℝ) * (s.oxygen : ℝ) := by ring

end Lean4Chemistry.Catalysis.COOxidation

