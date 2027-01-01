/-
Copyright (c) 2026 yhong-ut. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yhong-ut
-/

import Lean4catalysis.PhysicalChemistry.Kinetics
import Lean4catalysis.PhysicalChemistry.DetailedBalance
import Lean4catalysis.PhysicalChemistry.DimensionalKinetics
import Lean4catalysis.Catalysis.ElementarySteps
import Lean4catalysis.Evidence.Assumptions
import Mathlib.Tactic

/-!
# CO oxidation case study

This is a deliberately small paper adapter. It models the surface reaction
CO* + O* -> CO₂* by counts of the three adsorbates and proves the elemental
invariants that a microkinetic paper may rely on.
-/

namespace Lean4Catalysis.Catalysis.COOxidation

open Lean4Catalysis.PhysicalChemistry.Kinetics
open Lean4Catalysis.PhysicalChemistry.DetailedBalance
open Lean4Catalysis.PhysicalChemistry.DimensionalKinetics
open Lean4Catalysis.PhysicalChemistry.Microkinetics
open Lean4Catalysis.Catalysis.ElementarySteps
open Lean4Catalysis.Evidence.Assumptions
open Lean4Catalysis.Foundations.Units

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

def capacityBound (capacity : ℕ) (s : State) : Prop :=
  occupiedSites s ≤ capacity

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

def canReverse (s : State) : Prop :=
  0 < s.co2

def reverse (s : State) : State :=
  { co := s.co + 1
    oxygen := s.oxygen + 1
    co2 := s.co2 - 1 }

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

theorem reverse_carbon_conserved (s : State) (h : canReverse s) :
    carbonAtoms (reverse s) = carbonAtoms s := by
  simp [carbonAtoms, reverse]
  have hc : 1 ≤ s.co2 := by exact h
  have hc_eq : s.co2 - 1 + 1 = s.co2 := Nat.sub_add_cancel hc
  omega

theorem reverse_oxygen_conserved (s : State) (h : canReverse s) :
    oxygenAtoms (reverse s) = oxygenAtoms s := by
  unfold oxygenAtoms reverse
  have hc : 1 ≤ s.co2 := by exact h
  have halg : s.co + 1 + (s.oxygen + 1) + 2 * (s.co2 - 1) =
      s.co + s.oxygen + 2 * s.co2 := by
    ring_nf
    omega
  exact halg

theorem reverse_atomInvariant_conserved (s : State) (h : canReverse s) :
    atomInvariant (reverse s) = atomInvariant s := by
  unfold atomInvariant
  rw [reverse_carbon_conserved s h, reverse_oxygen_conserved s h]

theorem occupiedSites_increases (s : State) (h : canReverse s) :
    occupiedSites (reverse s) = occupiedSites s + 1 := by
  simp [occupiedSites, reverse]
  have hc : 1 ≤ s.co2 := by exact h
  have hc_eq : s.co2 - 1 + 1 = s.co2 := Nat.sub_add_cancel hc
  omega

def canReverseWithCapacity (capacity : ℕ) (s : State) : Prop :=
  canReverse s ∧ occupiedSites s + 1 ≤ capacity

theorem reverse_capacity_preserved (capacity : ℕ) (s : State)
    (h : canReverseWithCapacity capacity s) :
    capacityBound capacity (reverse s) := by
  unfold canReverseWithCapacity capacityBound at *
  rw [occupiedSites_increases s h.1]
  exact h.2

def reactionStep : InvariantStep State AtomInvariant atomInvariant where
  legal := canReact
  next := react
  preserve := atomInvariant_conserved

def reverseReactionStep : InvariantStep State AtomInvariant atomInvariant where
  legal := canReverse
  next := reverse
  preserve := reverse_atomInvariant_conserved

def boundedSurfaceMechanism :
    List (InvariantStep State AtomInvariant atomInvariant) :=
  [reactionStep, reverseReactionStep]

theorem reverse_react (s : State) (h : canReact s) :
    reverse (react s) = s := by
  unfold reverse react canReact at *
  have hco : 1 ≤ s.co := by omega
  have ho : 1 ≤ s.oxygen := by omega
  simp [Nat.sub_add_cancel hco, Nat.sub_add_cancel ho]

theorem boundedSurfaceMechanism_valid (s : State) (h : canReact s) :
    ValidInvariantPath s boundedSurfaceMechanism := by
  apply ValidInvariantPath.cons s reactionStep [reverseReactionStep]
    h
  apply ValidInvariantPath.cons (react s) reverseReactionStep []
  · exact Nat.zero_lt_succ s.co2
  · exact ValidInvariantPath.nil _

theorem boundedSurfaceMechanism_preserves_atomInvariant
    (s : State) (h : canReact s) :
    atomInvariant (runInvariant boundedSurfaceMechanism s) = atomInvariant s := by
  exact runInvariant_preserves s boundedSurfaceMechanism
    (boundedSurfaceMechanism_valid s h)

theorem boundedSurfaceMechanism_restores_state (s : State) (h : canReact s) :
    runInvariant boundedSurfaceMechanism s = s := by
  change reverse (react s) = s
  exact reverse_react s h

theorem boundedSurfaceMechanism_capacity_preserved
    (capacity : ℕ) (s : State) (hcapacity : capacityBound capacity s)
    (h : canReact s) :
    capacityBound capacity (runInvariant boundedSurfaceMechanism s) := by
  rw [boundedSurfaceMechanism_restores_state s h]
  exact hcapacity

noncomputable def coForwardRate (A Ea Rgas T : ℝ) (c : Concentration 3) : ℝ :=
  arrheniusRate A Ea Rgas T * c ⟨0, by omega⟩ * c ⟨1, by omega⟩

noncomputable def coReverseRate (A Ea Rgas T : ℝ) (c : Concentration 3) : ℝ :=
  arrheniusRate A Ea Rgas T * c ⟨2, by omega⟩

def coStoich : Fin 1 → Fin 3 → ℤ := fun _ i =>
  if i.val = 0 then -1 else if i.val = 1 then -1 else 1

noncomputable def coReversibleLaw (Af Ef Ar Er Rgas T : ℝ) : ReversibleLaw 3 1 where
  stoich := coStoich
  forward := fun c _ => coForwardRate Af Ef Rgas T c
  reverse := fun c _ => coReverseRate Ar Er Rgas T c

def carbonWeight : Fin 3 → ℝ := fun i =>
  if i.val = 1 then 0 else 1

def oxygenWeight : Fin 3 → ℝ := fun i =>
  if i.val = 2 then 2 else 1

theorem co_carbon_conserved (Af Ef Ar Er Rgas T : ℝ) :
    IsConserved (asRateLaw (coReversibleLaw Af Ef Ar Er Rgas T)) carbonWeight := by
  intro j
  have hj : j = ⟨0, by omega⟩ := Fin.eq_zero j
  subst j
  rw [Fin.sum_univ_three]
  norm_num [asRateLaw, coReversibleLaw, coStoich, carbonWeight]

theorem co_oxygen_conserved (Af Ef Ar Er Rgas T : ℝ) :
    IsConserved (asRateLaw (coReversibleLaw Af Ef Ar Er Rgas T)) oxygenWeight := by
  intro j
  have hj : j = ⟨0, by omega⟩ := Fin.eq_zero j
  subst j
  rw [Fin.sum_univ_three]
  norm_num [asRateLaw, coReversibleLaw, coStoich, oxygenWeight]

theorem co_carbon_rate_invariant (Af Ef Ar Er Rgas T : ℝ)
    (c : Concentration 3) :
    ∑ i, carbonWeight i *
      vectorField (coReversibleLaw Af Ef Ar Er Rgas T) c i = 0 :=
  vectorField_conserved _ c carbonWeight (co_carbon_conserved Af Ef Ar Er Rgas T)

theorem co_oxygen_rate_invariant (Af Ef Ar Er Rgas T : ℝ)
    (c : Concentration 3) :
    ∑ i, oxygenWeight i *
      vectorField (coReversibleLaw Af Ef Ar Er Rgas T) c i = 0 :=
  vectorField_conserved _ c oxygenWeight (co_oxygen_conserved Af Ef Ar Er Rgas T)

theorem co_detailed_balance_stationary
    (Af Ef Ar Er Rgas T : ℝ) (c : Concentration 3)
    (hdb : coForwardRate Af Ef Rgas T c = coReverseRate Ar Er Rgas T c) :
    IsStationary (coReversibleLaw Af Ef Ar Er Rgas T) c := by
  apply detailedBalance_stationary
  intro j
  have hj : j = ⟨0, by omega⟩ := Fin.eq_zero j
  subst j
  exact hdb

theorem occupiedSites_decreases (s : State) (h : canReact s) :
    occupiedSites (react s) + 1 = occupiedSites s := by
  unfold canReact at h
  have hco : 1 ≤ s.co := by omega
  have ho : 1 ≤ s.oxygen := by omega
  unfold occupiedSites react
  have halg : (s.co - 1) + (s.oxygen - 1) + (s.co2 + 1) + 1 =
      (s.co - 1 + 1) + (s.oxygen - 1 + 1) + s.co2 := by ring
  rw [halg, Nat.sub_add_cancel hco, Nat.sub_add_cancel ho]

theorem react_capacity_preserved (capacity : ℕ) (s : State)
    (hcapacity : capacityBound capacity s) (h : canReact s) :
    capacityBound capacity (react s) := by
  unfold capacityBound at *
  have hsites := occupiedSites_decreases s h
  omega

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

/-- Domain and prefactor assumptions used by the barrier monotonicity claim. -/
def rateAssumptions (A Rgas T : ℝ) : AssumptionLedger :=
  [ { label := "nonnegative Arrhenius prefactor"
      statement := 0 ≤ A
      kind := .kinetic
      sourceKind := .theory
      source := "CO oxidation rate law"
      description := "The attempt-frequency prefactor is nonnegative." }
    , { label := "positive gas constant"
        statement := 0 < Rgas
        kind := .domain
        sourceKind := .theory
        source := "Arrhenius rate domain"
        description := "The gas constant is positive in the physical domain." }
    , { label := "positive temperature"
        statement := 0 < T
        kind := .domain
        sourceKind := .theory
        source := "Arrhenius rate domain"
        description := "The temperature is positive in the physical domain." } ]

theorem rateAssumptions_extract (A Rgas T : ℝ)
    (h : AssumptionLedger.Satisfies (rateAssumptions A Rgas T)) :
    0 ≤ A ∧ 0 < Rgas ∧ 0 < T := by
  have hA : 0 ≤ A := by
    exact (AssumptionLedger.satisfies_cons_iff _ _).mp h |>.1
  have hrest := (AssumptionLedger.satisfies_cons_iff _ _).mp h |>.2
  have hR : 0 < Rgas := by
    exact (AssumptionLedger.satisfies_cons_iff _ _).mp hrest |>.1
  have hT : 0 < T := by
    exact (AssumptionLedger.satisfies_cons_iff _ _).mp
      ((AssumptionLedger.satisfies_cons_iff _ _).mp hrest |>.2) |>.1
  exact ⟨hA, hR, hT⟩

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

theorem rate_mono_barrier_of_assumptions
    (A Rgas T Ea₁ Ea₂ : ℝ) (s : State)
    (h : AssumptionLedger.Satisfies (rateAssumptions A Rgas T))
    (hEa : Ea₁ ≤ Ea₂) :
    rate A Ea₂ Rgas T s ≤ rate A Ea₁ Rgas T s := by
  have ⟨hA, hR, hT⟩ := rateAssumptions_extract A Rgas T h
  exact rate_mono_barrier A Rgas T Ea₁ Ea₂ s hA hR hT hEa

noncomputable def dimensionalRate (A : Frequency) (Ea : Energy)
    (Rgas : GasConstant) (T : Temperature) (s : State) : ℝ :=
  (arrheniusRateQ A Ea Rgas T).value * (s.co : ℝ) * (s.oxygen : ℝ)

theorem dimensionalRate_nonneg (A : Frequency) (Ea : Energy)
    (Rgas : GasConstant) (T : Temperature) (s : State) (hA : 0 ≤ A.value) :
    0 ≤ dimensionalRate A Ea Rgas T s := by
  unfold dimensionalRate
  exact mul_nonneg (mul_nonneg (arrheniusRateQ_nonneg A Ea Rgas T hA)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem dimensionalRate_pos (A : Frequency) (Ea : Energy)
    (Rgas : GasConstant) (T : Temperature) (s : State)
    (hA : 0 < A.value) (hstate : canReact s) :
    0 < dimensionalRate A Ea Rgas T s := by
  unfold dimensionalRate
  exact mul_pos (mul_pos (arrheniusRateQ_pos A Ea Rgas T hA)
    (Nat.cast_pos.mpr hstate.1)) (Nat.cast_pos.mpr hstate.2)

theorem dimensionalRate_mono_barrier (A : Frequency) (Ea₁ Ea₂ : Energy)
    (Rgas : GasConstant) (T : Temperature) (s : State)
    (hA : 0 ≤ A.value) (hR : 0 < Rgas.value) (hT : 0 < T.value)
    (hEa : Ea₁.value ≤ Ea₂.value) :
    dimensionalRate A Ea₂ Rgas T s ≤ dimensionalRate A Ea₁ Rgas T s := by
  have har : (arrheniusRateQ A Ea₂ Rgas T).value ≤
      (arrheniusRateQ A Ea₁ Rgas T).value :=
    arrheniusRateQ_mono_barrier A Ea₁ Ea₂ Rgas T hA hR hT hEa
  have hfactor : 0 ≤ (s.co : ℝ) * (s.oxygen : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold dimensionalRate
  calc
    (arrheniusRateQ A Ea₂ Rgas T).value * (s.co : ℝ) * (s.oxygen : ℝ) =
        (arrheniusRateQ A Ea₂ Rgas T).value *
          ((s.co : ℝ) * (s.oxygen : ℝ)) := by ring
    _ ≤ (arrheniusRateQ A Ea₁ Rgas T).value *
          ((s.co : ℝ) * (s.oxygen : ℝ)) :=
      mul_le_mul_of_nonneg_right har hfactor
    _ = (arrheniusRateQ A Ea₁ Rgas T).value * (s.co : ℝ) *
          (s.oxygen : ℝ) := by ring

end Lean4Catalysis.Catalysis.COOxidation

