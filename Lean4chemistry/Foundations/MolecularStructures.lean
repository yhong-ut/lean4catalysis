import Mathlib.Data.Fintype.Basic

/-!
# Isotopes and finite molecular graphs

These structures keep isotope labels and molecular connectivity explicit
without committing the core library to a particular element catalogue or
bond-valence model.
-/

namespace Lean4Chemistry.Foundations.MolecularStructures

/-- An isotope is an element label together with its mass number. -/
structure Isotope (E : Type) where
  element : E
  massNumber : ℕ
  deriving Repr

namespace Isotope

/-- The neutron count induced by an atomic-number function. -/
def neutronCount (protonNumber : E → ℕ) (x : Isotope E) : ℕ :=
  x.massNumber - protonNumber x.element

/-- An isotope is valid when its mass number contains its proton count. -/
def Valid (protonNumber : E → ℕ) (x : Isotope E) : Prop :=
  protonNumber x.element ≤ x.massNumber

theorem neutronCount_add_protons (protonNumber : E → ℕ) (x : Isotope E)
    (hvalid : Valid protonNumber x) :
    neutronCount protonNumber x + protonNumber x.element = x.massNumber := by
  unfold neutronCount Valid at *
  exact Nat.sub_add_cancel hvalid

end Isotope

/-- Bond multiplicity for the finite molecular graph representation. -/
inductive BondOrder
  | single
  | double
  | triple
  deriving DecidableEq, Repr

/-- A finite labelled molecular graph with undirected, loopless bonds. -/
structure MolecularGraph (V A : Type) [Fintype V] [DecidableEq V] where
  atom : V → A
  bond : V → V → Option BondOrder
  symmetric : ∀ u v, bond u v = bond v u
  loopless : ∀ u, bond u u = none

def bonded [Fintype V] [DecidableEq V] (M : MolecularGraph V A) (u v : V) : Prop :=
  M.bond u v ≠ none

theorem bonded_iff_symmetric [Fintype V] [DecidableEq V]
    (M : MolecularGraph V A) (u v : V) :
    bonded M u v ↔ bonded M v u := by
  unfold bonded
  rw [M.symmetric]

theorem not_bonded_self [Fintype V] [DecidableEq V]
    (M : MolecularGraph V A) (u : V) :
    ¬ bonded M u u := by
  unfold bonded
  rw [M.loopless]
  exact fun h => h rfl

/-- A molecular graph whose atom labels carry isotope information. -/
abbrev IsotopicMolecule (V E : Type) [Fintype V] [DecidableEq V] :=
  MolecularGraph V (Isotope E)

end Lean4Chemistry.Foundations.MolecularStructures
