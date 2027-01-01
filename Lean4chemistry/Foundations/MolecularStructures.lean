/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Isotopes and finite molecular graphs

These structures keep isotope labels and molecular connectivity explicit.
The core still accepts arbitrary element labels, while also exposing an
optional finite catalogue of all IUPAC element symbols. Bond-valence semantics
remain a separate layer.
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

/-- The finite IUPAC element catalogue, indexed by chemical symbol. -/
inductive ElementSymbol
  | H | He | Li | Be | B | C | N | O | F | Ne
  | Na | Mg | Al | Si | P | S | Cl | Ar | K | Ca
  | Sc | Ti | V | Cr | Mn | Fe | Co | Ni | Cu | Zn
  | Ga | Ge | As | Se | Br | Kr | Rb | Sr | Y | Zr
  | Nb | Mo | Tc | Ru | Rh | Pd | Ag | Cd | In | Sn
  | Sb | Te | I | Xe | Cs | Ba | La | Ce | Pr | Nd
  | Pm | Sm | Eu | Gd | Tb | Dy | Ho | Er | Tm | Yb
  | Lu | Hf | Ta | W | Re | Os | Ir | Pt | Au | Hg
  | Tl | Pb | Bi | Po | At | Rn | Fr | Ra | Ac | Th
  | Pa | U | Np | Pu | Am | Cm | Bk | Cf | Es | Fm
  | Md | No | Lr | Rf | Db | Sg | Bh | Hs | Mt | Ds
  | Rg | Cn | Nh | Fl | Mc | Lv | Ts | Og
  deriving DecidableEq, Repr, Fintype

namespace ElementSymbol

/-- Convert a catalogue symbol to its labelled element record. -/
def toElement : ElementSymbol → Element
  | .H => { symbol := "H", atomicNumber := 1 }
  | .He => { symbol := "He", atomicNumber := 2 }
  | .Li => { symbol := "Li", atomicNumber := 3 }
  | .Be => { symbol := "Be", atomicNumber := 4 }
  | .B => { symbol := "B", atomicNumber := 5 }
  | .C => { symbol := "C", atomicNumber := 6 }
  | .N => { symbol := "N", atomicNumber := 7 }
  | .O => { symbol := "O", atomicNumber := 8 }
  | .F => { symbol := "F", atomicNumber := 9 }
  | .Ne => { symbol := "Ne", atomicNumber := 10 }
  | .Na => { symbol := "Na", atomicNumber := 11 }
  | .Mg => { symbol := "Mg", atomicNumber := 12 }
  | .Al => { symbol := "Al", atomicNumber := 13 }
  | .Si => { symbol := "Si", atomicNumber := 14 }
  | .P => { symbol := "P", atomicNumber := 15 }
  | .S => { symbol := "S", atomicNumber := 16 }
  | .Cl => { symbol := "Cl", atomicNumber := 17 }
  | .Ar => { symbol := "Ar", atomicNumber := 18 }
  | .K => { symbol := "K", atomicNumber := 19 }
  | .Ca => { symbol := "Ca", atomicNumber := 20 }
  | .Sc => { symbol := "Sc", atomicNumber := 21 }
  | .Ti => { symbol := "Ti", atomicNumber := 22 }
  | .V => { symbol := "V", atomicNumber := 23 }
  | .Cr => { symbol := "Cr", atomicNumber := 24 }
  | .Mn => { symbol := "Mn", atomicNumber := 25 }
  | .Fe => { symbol := "Fe", atomicNumber := 26 }
  | .Co => { symbol := "Co", atomicNumber := 27 }
  | .Ni => { symbol := "Ni", atomicNumber := 28 }
  | .Cu => { symbol := "Cu", atomicNumber := 29 }
  | .Zn => { symbol := "Zn", atomicNumber := 30 }
  | .Ga => { symbol := "Ga", atomicNumber := 31 }
  | .Ge => { symbol := "Ge", atomicNumber := 32 }
  | .As => { symbol := "As", atomicNumber := 33 }
  | .Se => { symbol := "Se", atomicNumber := 34 }
  | .Br => { symbol := "Br", atomicNumber := 35 }
  | .Kr => { symbol := "Kr", atomicNumber := 36 }
  | .Rb => { symbol := "Rb", atomicNumber := 37 }
  | .Sr => { symbol := "Sr", atomicNumber := 38 }
  | .Y => { symbol := "Y", atomicNumber := 39 }
  | .Zr => { symbol := "Zr", atomicNumber := 40 }
  | .Nb => { symbol := "Nb", atomicNumber := 41 }
  | .Mo => { symbol := "Mo", atomicNumber := 42 }
  | .Tc => { symbol := "Tc", atomicNumber := 43 }
  | .Ru => { symbol := "Ru", atomicNumber := 44 }
  | .Rh => { symbol := "Rh", atomicNumber := 45 }
  | .Pd => { symbol := "Pd", atomicNumber := 46 }
  | .Ag => { symbol := "Ag", atomicNumber := 47 }
  | .Cd => { symbol := "Cd", atomicNumber := 48 }
  | .In => { symbol := "In", atomicNumber := 49 }
  | .Sn => { symbol := "Sn", atomicNumber := 50 }
  | .Sb => { symbol := "Sb", atomicNumber := 51 }
  | .Te => { symbol := "Te", atomicNumber := 52 }
  | .I => { symbol := "I", atomicNumber := 53 }
  | .Xe => { symbol := "Xe", atomicNumber := 54 }
  | .Cs => { symbol := "Cs", atomicNumber := 55 }
  | .Ba => { symbol := "Ba", atomicNumber := 56 }
  | .La => { symbol := "La", atomicNumber := 57 }
  | .Ce => { symbol := "Ce", atomicNumber := 58 }
  | .Pr => { symbol := "Pr", atomicNumber := 59 }
  | .Nd => { symbol := "Nd", atomicNumber := 60 }
  | .Pm => { symbol := "Pm", atomicNumber := 61 }
  | .Sm => { symbol := "Sm", atomicNumber := 62 }
  | .Eu => { symbol := "Eu", atomicNumber := 63 }
  | .Gd => { symbol := "Gd", atomicNumber := 64 }
  | .Tb => { symbol := "Tb", atomicNumber := 65 }
  | .Dy => { symbol := "Dy", atomicNumber := 66 }
  | .Ho => { symbol := "Ho", atomicNumber := 67 }
  | .Er => { symbol := "Er", atomicNumber := 68 }
  | .Tm => { symbol := "Tm", atomicNumber := 69 }
  | .Yb => { symbol := "Yb", atomicNumber := 70 }
  | .Lu => { symbol := "Lu", atomicNumber := 71 }
  | .Hf => { symbol := "Hf", atomicNumber := 72 }
  | .Ta => { symbol := "Ta", atomicNumber := 73 }
  | .W => { symbol := "W", atomicNumber := 74 }
  | .Re => { symbol := "Re", atomicNumber := 75 }
  | .Os => { symbol := "Os", atomicNumber := 76 }
  | .Ir => { symbol := "Ir", atomicNumber := 77 }
  | .Pt => { symbol := "Pt", atomicNumber := 78 }
  | .Au => { symbol := "Au", atomicNumber := 79 }
  | .Hg => { symbol := "Hg", atomicNumber := 80 }
  | .Tl => { symbol := "Tl", atomicNumber := 81 }
  | .Pb => { symbol := "Pb", atomicNumber := 82 }
  | .Bi => { symbol := "Bi", atomicNumber := 83 }
  | .Po => { symbol := "Po", atomicNumber := 84 }
  | .At => { symbol := "At", atomicNumber := 85 }
  | .Rn => { symbol := "Rn", atomicNumber := 86 }
  | .Fr => { symbol := "Fr", atomicNumber := 87 }
  | .Ra => { symbol := "Ra", atomicNumber := 88 }
  | .Ac => { symbol := "Ac", atomicNumber := 89 }
  | .Th => { symbol := "Th", atomicNumber := 90 }
  | .Pa => { symbol := "Pa", atomicNumber := 91 }
  | .U => { symbol := "U", atomicNumber := 92 }
  | .Np => { symbol := "Np", atomicNumber := 93 }
  | .Pu => { symbol := "Pu", atomicNumber := 94 }
  | .Am => { symbol := "Am", atomicNumber := 95 }
  | .Cm => { symbol := "Cm", atomicNumber := 96 }
  | .Bk => { symbol := "Bk", atomicNumber := 97 }
  | .Cf => { symbol := "Cf", atomicNumber := 98 }
  | .Es => { symbol := "Es", atomicNumber := 99 }
  | .Fm => { symbol := "Fm", atomicNumber := 100 }
  | .Md => { symbol := "Md", atomicNumber := 101 }
  | .No => { symbol := "No", atomicNumber := 102 }
  | .Lr => { symbol := "Lr", atomicNumber := 103 }
  | .Rf => { symbol := "Rf", atomicNumber := 104 }
  | .Db => { symbol := "Db", atomicNumber := 105 }
  | .Sg => { symbol := "Sg", atomicNumber := 106 }
  | .Bh => { symbol := "Bh", atomicNumber := 107 }
  | .Hs => { symbol := "Hs", atomicNumber := 108 }
  | .Mt => { symbol := "Mt", atomicNumber := 109 }
  | .Ds => { symbol := "Ds", atomicNumber := 110 }
  | .Rg => { symbol := "Rg", atomicNumber := 111 }
  | .Cn => { symbol := "Cn", atomicNumber := 112 }
  | .Nh => { symbol := "Nh", atomicNumber := 113 }
  | .Fl => { symbol := "Fl", atomicNumber := 114 }
  | .Mc => { symbol := "Mc", atomicNumber := 115 }
  | .Lv => { symbol := "Lv", atomicNumber := 116 }
  | .Ts => { symbol := "Ts", atomicNumber := 117 }
  | .Og => { symbol := "Og", atomicNumber := 118 }

attribute [simp] toElement

def symbol (e : ElementSymbol) : String := (e.toElement).symbol

def atomicNumber (e : ElementSymbol) : ℕ := (e.toElement).atomicNumber

end ElementSymbol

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

/-- Named element aliases used by the initial CO oxidation adapter and tests. -/
def hydrogen : Element := ElementSymbol.H.toElement

def carbon : Element := ElementSymbol.C.toElement

def oxygen : Element := ElementSymbol.O.toElement

/-- The initial paper-facing valence convention for the seeded elements.

  `none` means that this library has not selected a valence limit for the
  element. It does not assert a zero valence.
-/
def typicalValence? (e : Element) : Option ℕ :=
  match e.atomicNumber with
  | 1 => some 1
  | 6 => some 4
  | 8 => some 2
  | _ => none

theorem hydrogen_typicalValence : hydrogen.typicalValence? = some 1 := by
  rfl

theorem carbon_typicalValence : carbon.typicalValence? = some 4 := by
  rfl

theorem oxygen_typicalValence : oxygen.typicalValence? = some 2 := by
  rfl

theorem typicalValence_unknown_of_atomicNumber_not_one_six_eight
    (e : Element) (h : e.atomicNumber ≠ 1)
    (h6 : e.atomicNumber ≠ 6) (h8 : e.atomicNumber ≠ 8) :
    e.typicalValence? = none := by
  simp [typicalValence?]

end Element

/-- Bond multiplicity for the finite molecular graph representation. -/
inductive BondOrder
  | single
  | double
  | triple
  deriving DecidableEq, Repr

def BondOrder.value : BondOrder → ℕ
  | .single => 1
  | .double => 2
  | .triple => 3

def bondMultiplicity : Option BondOrder → ℕ
  | none => 0
  | some order => order.value

/-- A finite labelled molecular graph with undirected, loopless bonds. -/
structure MolecularGraph (V A : Type) [Fintype V] [DecidableEq V] where
  atom : V → A
  bond : V → V → Option BondOrder
  symmetric : ∀ u v, bond u v = bond v u
  loopless : ∀ u, bond u u = none

def bonded [Fintype V] [DecidableEq V] (M : MolecularGraph V A) (u v : V) : Prop :=
  M.bond u v ≠ none

def valence [Fintype V] [DecidableEq V] (M : MolecularGraph V A) (u : V) : ℕ :=
  ∑ v, bondMultiplicity (M.bond u v)

def ValenceBound [Fintype V] [DecidableEq V] (M : MolecularGraph V A)
    (maxValence : A → ℕ) : Prop :=
  ∀ u, valence M u ≤ maxValence (M.atom u)

def TypicalValenceBound [Fintype V] [DecidableEq V]
    (M : MolecularGraph V Element) : Prop :=
  ∀ u maxValence, (M.atom u).typicalValence? = some maxValence →
    valence M u ≤ maxValence

theorem typicalValenceBound_of_valenceBound [Fintype V] [DecidableEq V]
    (M : MolecularGraph V Element) (maxValence : Element → ℕ)
    (hbound : ValenceBound M maxValence)
    (hcompat : ∀ e max, e.typicalValence? = some max → maxValence e ≤ max) :
    TypicalValenceBound M := by
  intro u max hmax
  exact le_trans (hbound u) (hcompat (M.atom u) max hmax)

theorem valence_nonneg [Fintype V] [DecidableEq V]
    (M : MolecularGraph V A) (u : V) :
    0 ≤ valence M u := Nat.zero_le _

theorem valence_zero_of_no_bonds [Fintype V] [DecidableEq V]
    (M : MolecularGraph V A) (u : V)
    (h : ∀ v, M.bond u v = none) :
    valence M u = 0 := by
  simp [valence, h, bondMultiplicity]

theorem valence_pos_of_bond [Fintype V] [DecidableEq V]
    (M : MolecularGraph V A) (u v : V) (h : bonded M u v) :
    0 < valence M u := by
  unfold valence
  have hpositive : 0 < bondMultiplicity (M.bond u v) := by
    cases horder : M.bond u v with
    | none => exact (h horder).elim
    | some order => cases order <;> simp [bondMultiplicity, BondOrder.value]
  have hle : bondMultiplicity (M.bond u v) ≤
      ∑ x : V, bondMultiplicity (M.bond u x) := by
    exact Finset.single_le_sum
      (f := fun x : V => bondMultiplicity (M.bond u x))
      (s := (Finset.univ : Finset V))
      (fun x _ => Nat.zero_le _) (Finset.mem_univ v)
  exact lt_of_lt_of_le hpositive hle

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

/-- A finite molecular graph count weighted by its atom labels. -/
def weightedAtomCount [Fintype V] [DecidableEq V]
    (M : MolecularGraph V A) (weight : A → ℕ) : ℕ :=
  ∑ v, weight (M.atom v)

theorem weightedAtomCount_eq_of_atom_eq [Fintype V] [DecidableEq V]
    (M N : MolecularGraph V A) (weight : A → ℕ)
    (hlabels : ∀ v, M.atom v = N.atom v) :
    weightedAtomCount M weight = weightedAtomCount N weight := by
  unfold weightedAtomCount
  apply Finset.sum_congr rfl
  intro v _
  rw [hlabels v]

/-- A finite isotopic molecule count weighted by its element labels. -/
def weightedElementCount [Fintype V] [DecidableEq V]
    (M : MolecularGraph V (Isotope E)) (weight : E → ℕ) : ℕ :=
  ∑ v, weight (M.atom v).element

theorem weightedElementCount_eq_of_element_eq [Fintype V] [DecidableEq V]
    (M N : MolecularGraph V (Isotope E)) (weight : E → ℕ)
    (hlabels : ∀ v, (M.atom v).element = (N.atom v).element) :
    weightedElementCount M weight = weightedElementCount N weight := by
  unfold weightedElementCount
  apply Finset.sum_congr rfl
  intro v _
  rw [hlabels v]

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
