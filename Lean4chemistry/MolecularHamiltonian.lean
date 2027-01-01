/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Physlib.QuantumMechanics.Hydrogen.Basic

/-!
# Layer 0: the molecular Hamiltonian

The bottom of the stack. Everything above this file — Born–Oppenheimer
surfaces, pair potentials such as Lennard-Jones, partition functions,
thermodynamics — is derived from, or is an explicitly labeled model of,
the object defined here.

## Assumptions (each is a modeling choice, recorded, not hidden)

1. Non-relativistic quantum mechanics: kinetic energies are `p²/2m`.
   Relativistic corrections (fine structure, spin–orbit) are absent.
2. Nuclei and electrons are point charges; finite nuclear size absent.
3. The only interaction is Coulomb's law, with constant
   `k = e²/(4πε₀)` carried as a positive parameter `coulombConst`
   (to be instantiated from Physlib's constants/units layer).
4. No external fields.
5. Spin does not appear in the Hamiltonian (it enters later through
   antisymmetry of the electronic wavefunction — Pauli principle —
   which is a constraint on states, not a term in `H`).

## The Hamiltonian

For `nN` nuclei (charges `Z_A e`, masses `M_A`, positions `R_A`) and
`nE` electrons (mass `mₑ`, positions `r_i`):

  H = T_n + T_e + V_nn + V_ne + V_ee

  T_n = Σ_A −(ℏ²/2M_A) ∇²_{R_A},   T_e = Σ_i −(ℏ²/2mₑ) ∇²_{r_i}
  V_nn = Σ_{A<B} k Z_A Z_B / |R_A − R_B|
  V_ne = −Σ_{A,i} k Z_A / |r_i − R_A|
  V_ee = Σ_{i<j} k / |r_i − r_j|

This file formalizes the potential-energy part `V = V_nn + V_ne + V_ee`
as a function of a nuclear and an electronic configuration, and the
kinetic part as formal data (masses), because the operator-theoretic
realization (self-adjointness on a multi-particle Hilbert space) is
Physlib's layer: its `Hamiltonian` structure and single-particle
`SpaceDQuantumSystem`/`HydrogenAtom` are the one-nucleus, one-electron
special case, recovered below as `potentialEnergy_hydrogen`.
-/

namespace ChemPlayground.MolecularHamiltonian

open Finset

/-- A nucleus: charge number `Z` (charge `Z·e`) and mass. -/
structure Nucleus where
  Z : ℕ
  mass : ℝ
  mass_pos : 0 < mass

/-- A molecular system: finitely many nuclei and electrons, with the
    Coulomb constant `k = e²/(4πε₀)` and electron mass as parameters. -/
structure MolecularSystem where
  nN : ℕ
  nE : ℕ
  nuclei : Fin nN → Nucleus
  electronMass : ℝ
  electronMass_pos : 0 < electronMass
  coulombConst : ℝ
  coulombConst_pos : 0 < coulombConst

namespace MolecularSystem

variable (S : MolecularSystem)

/-- Nuclear configuration: a position in ℝ³ for each nucleus. -/
abbrev NuclearConfig := Fin S.nN → EuclideanSpace ℝ (Fin 3)

/-- Electronic configuration: a position in ℝ³ for each electron. -/
abbrev ElectronicConfig := Fin S.nE → EuclideanSpace ℝ (Fin 3)

/-- Nucleus–nucleus repulsion `V_nn`. -/
noncomputable def potentialNN (R : S.NuclearConfig) : ℝ :=
  ∑ p ∈ (univ : Finset (Fin S.nN × Fin S.nN)).filter (fun p => p.1 < p.2),
    S.coulombConst * (S.nuclei p.1).Z * (S.nuclei p.2).Z / ‖R p.1 - R p.2‖

/-- Nucleus–electron attraction `V_ne`. -/
noncomputable def potentialNE (R : S.NuclearConfig) (r : S.ElectronicConfig) : ℝ :=
  -∑ A : Fin S.nN, ∑ i : Fin S.nE,
    S.coulombConst * (S.nuclei A).Z / ‖r i - R A‖

/-- Electron–electron repulsion `V_ee`. -/
noncomputable def potentialEE (r : S.ElectronicConfig) : ℝ :=
  ∑ p ∈ (univ : Finset (Fin S.nE × Fin S.nE)).filter (fun p => p.1 < p.2),
    S.coulombConst / ‖r p.1 - r p.2‖

/-- Total Coulomb potential energy `V = V_nn + V_ne + V_ee`.
    The full Hamiltonian is `H = T_n + T_e + V`; see file header. -/
noncomputable def potentialEnergy (R : S.NuclearConfig) (r : S.ElectronicConfig) : ℝ :=
  S.potentialNN R + S.potentialNE R r + S.potentialEE r

/-- Physical domain: no two particles coincide, so every Coulomb
    denominator below is nonzero. In Lean `x / 0 = 0`, so the sums are
    total; this predicate records where they mean physics. -/
structure IsCoalescenceFree (R : S.NuclearConfig) (r : S.ElectronicConfig) : Prop where
  nn : ∀ A B : Fin S.nN, A ≠ B → R A ≠ R B
  ne : ∀ A : Fin S.nN, ∀ i : Fin S.nE, r i ≠ R A
  ee : ∀ i j : Fin S.nE, i ≠ j → r i ≠ r j

theorem norm_nn_ne_of_free {R : S.NuclearConfig} {r : S.ElectronicConfig}
    (h : S.IsCoalescenceFree R r) {A B : Fin S.nN} (hne : A ≠ B) :
    ‖R A - R B‖ ≠ 0 := by
  rw [norm_ne_zero_iff]
  exact sub_ne_zero.mpr (h.nn A B hne)

theorem norm_ne_ne_of_free {R : S.NuclearConfig} {r : S.ElectronicConfig}
    (h : S.IsCoalescenceFree R r) (A : Fin S.nN) (i : Fin S.nE) :
    ‖r i - R A‖ ≠ 0 := by
  rw [norm_ne_zero_iff]
  exact sub_ne_zero.mpr (h.ne A i)

theorem norm_ee_ne_of_free {R : S.NuclearConfig} {r : S.ElectronicConfig}
    (h : S.IsCoalescenceFree R r) {i j : Fin S.nE} (hne : i ≠ j) :
    ‖r i - r j‖ ≠ 0 := by
  rw [norm_ne_zero_iff]
  exact sub_ne_zero.mpr (h.ee i j hne)

/-- Nuclear repulsion is nonnegative (`Z ≥ 0`, `k > 0`). -/
theorem potentialNN_nonneg (R : S.NuclearConfig) : 0 ≤ S.potentialNN R := by
  unfold potentialNN
  apply Finset.sum_nonneg
  intro p _
  have hc := S.coulombConst_pos.le
  have h1 : (0 : ℝ) ≤ ((S.nuclei p.1).Z : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ((S.nuclei p.2).Z : ℝ) := Nat.cast_nonneg _
  exact div_nonneg (mul_nonneg (mul_nonneg hc h1) h2) (norm_nonneg _)

/-- Electron repulsion is nonnegative. -/
theorem potentialEE_nonneg (r : S.ElectronicConfig) : 0 ≤ S.potentialEE r := by
  unfold potentialEE
  apply Finset.sum_nonneg
  intro p _
  exact div_nonneg S.coulombConst_pos.le (norm_nonneg _)

/-- Clamped-nuclei electronic potential `V_ne + V_ee`: the part solved
    at fixed `R` in the Born–Oppenheimer step. -/
noncomputable def electronicPotential
    (R : S.NuclearConfig) (r : S.ElectronicConfig) : ℝ :=
  S.potentialNE R r + S.potentialEE r

/-- Born–Oppenheimer split: `V = V_nn(R) + V_elec(R; r)`. -/
theorem potentialEnergy_eq_nuclear_plus_electronic
    (R : S.NuclearConfig) (r : S.ElectronicConfig) :
    S.potentialEnergy R r = S.potentialNN R + S.electronicPotential R r := by
  unfold potentialEnergy electronicPotential
  rw [add_assoc]

/-- With no electrons there is no `V_ne` or `V_ee`. -/
theorem potentialEnergy_of_no_electrons (h : S.nE = 0)
    (R : S.NuclearConfig) (r : S.ElectronicConfig) :
    S.potentialEnergy R r = S.potentialNN R := by
  unfold potentialEnergy potentialNE potentialEE
  have : IsEmpty (Fin S.nE) := ⟨fun i => by have := i.isLt; omega⟩
  simp

/-- With a single nucleus there is no `V_nn` (no pairs). -/
theorem potentialNN_single (h : S.nN = 1) (R : S.NuclearConfig) :
    S.potentialNN R = 0 := by
  unfold potentialNN
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have h1 : p.1.val < 1 := h ▸ p.1.isLt
  have h2 : p.2.val < 1 := h ▸ p.2.isLt
  omega

/-- With a single electron there is no `V_ee` (no pairs). -/
theorem potentialEE_single (h : S.nE = 1) (r : S.ElectronicConfig) :
    S.potentialEE r = 0 := by
  unfold potentialEE
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have h1 : p.1.val < 1 := h ▸ p.1.isLt
  have h2 : p.2.val < 1 := h ▸ p.2.isLt
  omega

/-- Hydrogen: one nucleus of charge `Z` at the origin, one electron.
    The potential energy is exactly Physlib's `HydrogenAtom` potential
    `−k·‖x‖⁻¹` (with `k = coulombConst · Z`): the molecular Hamiltonian's
    one-nucleus, one-electron special case is the system Physlib
    already formalizes. -/
theorem potentialEnergy_hydrogen (hN : S.nN = 1) (hE : S.nE = 1)
    (R : S.NuclearConfig) (r : S.ElectronicConfig)
    (hR : ∀ A, R A = 0) :
    S.potentialEnergy R r =
      -S.coulombConst * (S.nuclei ⟨0, by omega⟩).Z * ‖r ⟨0, by omega⟩‖⁻¹ := by
  rw [potentialEnergy, S.potentialNN_single hN, S.potentialEE_single hE,
    zero_add, add_zero]
  unfold potentialNE
  have hA : ∀ A : Fin S.nN, A = ⟨0, by omega⟩ := by
    intro A
    apply Fin.ext
    have : A.val < 1 := hN ▸ A.isLt
    omega
  have hi : ∀ i : Fin S.nE, i = ⟨0, by omega⟩ := by
    intro i
    apply Fin.ext
    have : i.val < 1 := hE ▸ i.isLt
    omega
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [hR]
      ring
    · intro i _ hne
      exact absurd (hi i) hne
    · simp
  · intro A _ hne
    exact absurd (hA A) hne
  · simp

/-- The one-nucleus, one-electron system as a Physlib `HydrogenAtom`:
    this is the actual citation — our layer constructs Physlib's
    object, with mass `mₑ` and Coulomb coefficient `k = coulombConst·Z`. -/
noncomputable def toHydrogenAtom (hN : S.nN = 1) : QuantumMechanics.HydrogenAtom 3 where
  m := S.electronMass
  hm := S.electronMass_pos
  potential := fun x => -(S.coulombConst * (S.nuclei ⟨0, by omega⟩).Z) * ‖x‖⁻¹
  k := S.coulombConst * (S.nuclei ⟨0, by omega⟩).Z
  coulomb_potential := rfl

/-- Our potential energy for hydrogen equals Physlib's hydrogen
    potential evaluated at the electron position (transported from
    `EuclideanSpace ℝ (Fin 3)` to Physlib's `Space 3`, same coordinates). -/
theorem potentialEnergy_eq_hydrogenAtom_potential (hN : S.nN = 1) (hE : S.nE = 1)
    (R : S.NuclearConfig) (r : S.ElectronicConfig) (hR : ∀ A, R A = 0) :
    S.potentialEnergy R r =
      (S.toHydrogenAtom hN).potential (Space.homEuclideanSpaceSpace 3 (r ⟨0, by omega⟩)) := by
  rw [S.potentialEnergy_hydrogen hN hE R r hR]
  have hnorm : ‖Space.homEuclideanSpaceSpace 3 (r ⟨0, by omega⟩)‖ =
      ‖r ⟨0, by omega⟩‖ := by
    simp [Space.norm_eq, EuclideanSpace.norm_eq,
      Space.homEuclideanSpaceSpace, sq_abs]
  unfold toHydrogenAtom
  simp only [hnorm]
  ring

/-- Nuclear velocities: a velocity in ℝ³ per nucleus. -/
abbrev NuclearVelocities := Fin S.nN → EuclideanSpace ℝ (Fin 3)

/-- Electronic velocities: a velocity in ℝ³ per electron. -/
abbrev ElectronicVelocities := Fin S.nE → EuclideanSpace ℝ (Fin 3)

/-- Nuclear kinetic energy `T_n = Σ ½ M_A ‖v_A‖²`. -/
noncomputable def kineticN (V : S.NuclearVelocities) : ℝ :=
  ∑ A : Fin S.nN, (1 / 2 : ℝ) * (S.nuclei A).mass * ‖V A‖ ^ 2

/-- Electronic kinetic energy `T_e = Σ ½ mₑ ‖v_i‖²`. -/
noncomputable def kineticE (W : S.ElectronicVelocities) : ℝ :=
  ∑ i : Fin S.nE, (1 / 2 : ℝ) * S.electronMass * ‖W i‖ ^ 2

/-- Total classical energy `E = T_n + T_e + V`. -/
noncomputable def totalEnergy (R : S.NuclearConfig) (V : S.NuclearVelocities)
    (r : S.ElectronicConfig) (W : S.ElectronicVelocities) : ℝ :=
  S.kineticN V + S.kineticE W + S.potentialEnergy R r

/-- Nuclear kinetic energy is nonnegative (masses are positive). -/
theorem kineticN_nonneg (V : S.NuclearVelocities) : 0 ≤ S.kineticN V := by
  unfold kineticN
  apply Finset.sum_nonneg
  intro A _
  have hm : (0 : ℝ) ≤ (S.nuclei A).mass := (S.nuclei A).mass_pos.le
  exact mul_nonneg (mul_nonneg (by norm_num) hm) (pow_nonneg (norm_nonneg _) 2)

/-- Electronic kinetic energy is nonnegative. -/
theorem kineticE_nonneg (W : S.ElectronicVelocities) : 0 ≤ S.kineticE W := by
  unfold kineticE
  apply Finset.sum_nonneg
  intro i _
  have hm := S.electronMass_pos.le
  exact mul_nonneg (mul_nonneg (by norm_num) hm) (pow_nonneg (norm_nonneg _) 2)

/-- At rest there is no nuclear kinetic energy. -/
theorem kineticN_zero : S.kineticN (fun _ => 0) = 0 := by
  unfold kineticN
  apply Finset.sum_eq_zero
  intro A _
  simp

/-- At rest there is no electronic kinetic energy. -/
theorem kineticE_zero : S.kineticE (fun _ => 0) = 0 := by
  unfold kineticE
  apply Finset.sum_eq_zero
  intro i _
  simp

/-- Born–Oppenheimer shape: total = nuclear kinetic + clamped-nuclei part
    (electronic kinetic plus the full Coulomb potential at fixed `R`). -/
theorem totalEnergy_eq_nuclear_plus_clamped (R : S.NuclearConfig)
    (V : S.NuclearVelocities) (r : S.ElectronicConfig)
    (W : S.ElectronicVelocities) :
    S.totalEnergy R V r W
      = S.kineticN V + (S.kineticE W + S.potentialEnergy R r) := by
  unfold totalEnergy
  rw [add_assoc]
end MolecularSystem

end ChemPlayground.MolecularHamiltonian
