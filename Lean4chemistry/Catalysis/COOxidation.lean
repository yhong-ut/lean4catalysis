import Mathlib.Tactic

/-!
# CO oxidation case study

This is a deliberately small paper adapter. It models the surface reaction
CO* + O* -> CO₂* by counts of the three adsorbates and proves the elemental
invariants that a microkinetic paper may rely on.
-/

namespace Lean4Chemistry.Catalysis.COOxidation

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

end Lean4Chemistry.Catalysis.COOxidation

