/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.MolecularHamiltonian
import Mathlib.Data.Set.Defs

/-!
# Operator domains for molecular Hamiltonians

The Coulomb formula is total in Lean because division by zero is defined.
Its physical operator domain is smaller: configurations with particle
coalescences must be excluded, and an unbounded kinetic operator needs an
additional regularity assumption.  This file records those assumptions
explicitly without claiming self-adjointness.
-/

namespace ChemPlayground.MolecularHamiltonian

open Set

namespace MolecularSystem

variable (S : MolecularSystem)

/- A configuration is the pair of nuclear and electronic positions. -/
abbrev Configuration := S.NuclearConfig × S.ElectronicConfig

/- The Coulomb (potential-energy) domain excludes all coalescences. -/
def PotentialDomain : Set S.Configuration :=
  {q | S.IsCoalescenceFree q.1 q.2}

theorem mem_potentialDomain_iff (q : S.Configuration) :
    q ∈ S.PotentialDomain ↔ S.IsCoalescenceFree q.1 q.2 := Iff.rfl

/- A kinetic domain is supplied as data.  This leaves the analytic choice
   of Sobolev regularity open while making it part of the model. -/
structure KineticDomain where
  carrier : Set S.Configuration

/- The full Hamiltonian domain is the intersection of kinetic regularity and
   the Coulomb domain. -/
def HamiltonianDomain (K : S.KineticDomain) : Set S.Configuration :=
  K.carrier ∩ S.PotentialDomain

theorem mem_hamiltonianDomain_iff (K : S.KineticDomain) (q : S.Configuration) :
    q ∈ S.HamiltonianDomain K ↔ q ∈ K.carrier ∧ S.IsCoalescenceFree q.1 q.2 := by
  rfl

theorem hamiltonianDomain_subset_potentialDomain (K : S.KineticDomain) :
    S.HamiltonianDomain K ⊆ S.PotentialDomain := by
  intro q hq
  exact hq.2

theorem hamiltonianDomain_subset_kineticDomain (K : S.KineticDomain) :
    S.HamiltonianDomain K ⊆ K.carrier := by
  intro q hq
  exact hq.1

theorem coalescenceFree_of_mem_hamiltonianDomain
    (K : S.KineticDomain) {q : S.Configuration}
    (hq : q ∈ S.HamiltonianDomain K) :
    S.IsCoalescenceFree q.1 q.2 :=
  hq.2

/- Any chosen kinetic domain gives a well-defined restriction of the Coulomb
   energy to the full operator domain. -/
noncomputable def hamiltonianPotential (K : S.KineticDomain)
    (q : S.HamiltonianDomain K) : ℝ :=
  S.potentialEnergy q.val.1 q.val.2

theorem hamiltonianPotential_eq (K : S.KineticDomain)
    (q : S.HamiltonianDomain K) :
    S.hamiltonianPotential K q = S.potentialEnergy q.val.1 q.val.2 := rfl

/- The maximal formal domain obtained when no kinetic restriction is imposed. -/
def unrestrictedKineticDomain : S.KineticDomain where
  carrier := Set.univ

theorem unrestricted_hamiltonianDomain_eq_potentialDomain :
    S.HamiltonianDomain S.unrestrictedKineticDomain = S.PotentialDomain := by
  ext q
  simp [HamiltonianDomain, unrestrictedKineticDomain]

end MolecularSystem

end ChemPlayground.MolecularHamiltonian
