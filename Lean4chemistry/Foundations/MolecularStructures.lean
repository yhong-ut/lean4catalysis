import Mathlib.Data.Finset.Card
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

/-- A named chemical element with its atomic number. -/
structure Element where
  symbol : String
  atomicNumber : ℕ
  deriving DecidableEq, Repr

namespace Element

/-- Construct an isotope label for this element. -/
def isotope (e : Element) (massNumber : ℕ) : Isotope Element :=
  ⟨e, massNumber⟩

theorem isotope_valid (e : Element) (massNumber : ℕ)
    (h : e.atomicNumber ≤ massNumber) :
    Isotope.Valid (fun x : Element => x.atomicNumber) (e.isotope massNumber) := by
  exact h

theorem isotope_neutronCount (e : Element) (massNumber : ℕ) :
    Isotope.neutronCount (fun x : Element => x.atomicNumber) (e.isotope massNumber) =
      massNumber - e.atomicNumber := rfl

/-- The elements used by the initial CO oxidation adapter and tests. -/
def hydrogen : Element :=
  { symbol := "H", atomicNumber := 1 }

def carbon : Element :=
  { symbol := "C", atomicNumber := 6 }

def oxygen : Element :=
  { symbol := "O", atomicNumber := 8 }

end Element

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

/-- Count vertices carrying a given atom label. -/
def atomCount [Fintype V] [DecidableEq V] [DecidableEq A]
    (M : MolecularGraph V A) (a : A) : ℕ :=
  (Finset.univ.filter (fun v => M.atom v = a)).card

/-- Count vertices carrying a given element in an isotopic molecule. -/
def elementCount [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : MolecularGraph V (Isotope E)) (e : E) : ℕ :=
  (Finset.univ.filter (fun v => (M.atom v).element = e)).card

theorem atomCount_nonneg [Fintype V] [DecidableEq V] [DecidableEq A]
    (M : MolecularGraph V A) (a : A) :
    0 ≤ atomCount M a := Nat.zero_le _

theorem elementCount_nonneg [Fintype V] [DecidableEq V] [DecidableEq E]
    (M : MolecularGraph V (Isotope E)) (e : E) :
    0 ≤ elementCount M e := Nat.zero_le _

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
