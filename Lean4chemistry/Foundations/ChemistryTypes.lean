/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Typed chemical species and phases

Species composition and phase membership are kept separate from reaction
stoichiometry. This lets a paper model distinguish a gas molecule from the
same chemical formula adsorbed at a surface site.
-/

namespace Lean4Chemistry.Foundations.ChemistryTypes

inductive Phase
  | gas
  | liquid
  | bulkSolid
  | surface
  | interface
  deriving DecidableEq, Repr

def Phase.isSurface : Phase → Prop
  | .surface => True
  | .interface => True
  | _ => False

theorem Phase.isSurface_surface : Phase.isSurface .surface := trivial

theorem Phase.isSurface_interface : Phase.isSurface .interface := trivial

theorem Phase.not_isSurface_gas : ¬ Phase.isSurface .gas := by simp [Phase.isSurface]

theorem Phase.not_isSurface_liquid : ¬ Phase.isSurface .liquid := by
  simp [Phase.isSurface]

theorem Phase.not_isSurface_bulkSolid : ¬ Phase.isSurface .bulkSolid := by
  simp [Phase.isSurface]

/- A species is represented by elemental counts and an integer charge. -/
structure Species (E : Type) where
  composition : E → ℕ
  charge : ℤ

def atomCount (X : Species E) (e : E) : ℕ := X.composition e

def totalAtoms [Fintype E] (X : Species E) : ℕ :=
  ∑ e, X.composition e

theorem atomCount_nonneg (X : Species E) (e : E) :
    0 ≤ atomCount X e := Nat.zero_le _

theorem totalAtoms_nonneg [Fintype E] (X : Species E) :
    0 ≤ totalAtoms X := Nat.zero_le _

/- A phase-qualified species is the unit used by multiphase mechanisms. -/
structure PhaseSpecies (E : Type) where
  species : Species E
  phase : Phase

def PhaseSpecies.composition (X : PhaseSpecies E) : E → ℕ :=
  X.species.composition

def PhaseSpecies.charge (X : PhaseSpecies E) : ℤ :=
  X.species.charge

def PhaseSpecies.isSurfaceSpecies (X : PhaseSpecies E) : Prop :=
  X.phase.isSurface

theorem PhaseSpecies.surface_of_surface (X : Species E) :
    (⟨X, Phase.surface⟩ : PhaseSpecies E).isSurfaceSpecies :=
  Phase.isSurface_surface

theorem PhaseSpecies.surface_of_interface (X : Species E) :
    (⟨X, Phase.interface⟩ : PhaseSpecies E).isSurfaceSpecies :=
  Phase.isSurface_interface

/- One amount entry is useful for evidence records and finite inventories. -/
structure AmountEntry (E : Type) where
  material : PhaseSpecies E
  amount : ℕ

def AmountEntry.elementAmount [Fintype E] (x : AmountEntry E) (e : E) : ℕ :=
  x.amount * x.material.composition e

theorem AmountEntry.elementAmount_nonneg [Fintype E] (x : AmountEntry E) (e : E) :
    0 ≤ AmountEntry.elementAmount x e := Nat.zero_le _

end Lean4Chemistry.Foundations.ChemistryTypes

