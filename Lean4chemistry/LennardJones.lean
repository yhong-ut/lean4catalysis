/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First example: Lennard–Jones pair potential and the classical H–H dimer

Granularity note: a "theorem" here is one checkable mathematical fact
about a defined model — e.g. "the potential is bounded below by `-ε`",
"the force vanishes exactly at the equilibrium separation". Mathlib
supplies the analysis/algebra substrate (real powers, derivatives,
ordered-field arithmetic); Physlib supplies physics definitions and
constants where we want them. The chemistry content — which potential,
which parameters, what counts as the dimer — is ours to state.

Model: two neutral atoms at separation `r > 0`, well depth `ε > 0`,
zero-crossing distance `σ > 0`.

  V(r) = 4ε[(σ/r)¹² − (σ/r)⁶],   F(r) = −V′(r) = (24ε/r)[2(σ/r)¹² − (σ/r)⁶]

`F > 0` means repulsive (pushing the atoms apart), `F < 0` attractive.
For H–H this is a classical caricature of the dimer: equilibrium bond
length `2^(1/6)σ`, dissociation energy `ε` (real H₂: Morse-like,
Dₑ ≈ 4.75 eV, rₑ ≈ 0.74 Å — LJ is the wrong shape, right skeleton).
-/

namespace ChemPlayground.LennardJones

/-!
## Where the form comes from

The `ε, σ` form is a reparameterization, not a first-principles result.
Start from the two-term ansatz

  V(r) = A / r¹² − B / r⁶.

The attractive `−B/r⁶` is London dispersion: two neutral atoms with
fluctuating dipoles attract as `−C₆/r⁶` at long range (second-order
perturbation theory; `B = C₆ > 0`). The repulsive `A/r¹²` has no such
derivation — real short-range repulsion from Pauli exclusion is roughly
exponential (Born–Mayer). The power 12 is Lennard-Jones's empirical
choice, made because it is the square of 6 and therefore cheap to
compute; `A > 0` is fitted.

Given `A, B > 0`, define the well depth and zero-crossing by
`ε = B²/(4A)` and `σ = (A/B)^(1/6)`. Then `A = 4εσ¹²` and
`B = 4εσ⁶`, which is exactly the `ε, σ` form below
(`potential_eq_pairPotential`). So the physics input is: dispersion
attraction `∝ r⁻⁶`, a steep fitted repulsion `∝ r⁻¹²`, and two fitted
constants repackaged as depth and size. Everything after that is
mathematics.
-/

/-- Two-term ansatz: fitted repulsion `A/r¹²`, London dispersion `−B/r⁶`. -/
noncomputable def pairPotential (A B r : ℝ) : ℝ :=
  A / r ^ 12 - B / r ^ 6

/-- Lennard–Jones pair potential. -/
noncomputable def potential (ε σ r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)

/-- Radial force, `F = -dV/dr`; positive is repulsive. -/
noncomputable def force (ε σ r : ℝ) : ℝ :=
  24 * ε / r * (2 * (σ / r) ^ 12 - (σ / r) ^ 6)

/-- Equilibrium separation of the classical dimer. -/
noncomputable def rEq (σ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 6 : ℝ) * σ

/-- The `ε, σ` form is the two-term ansatz with `A = 4εσ¹²`, `B = 4εσ⁶`:
    the reparameterization step, as a theorem rather than a definition. -/
theorem potential_eq_pairPotential (ε σ r : ℝ) :
    potential ε σ r = pairPotential (4 * ε * σ ^ 12) (4 * ε * σ ^ 6) r := by
  unfold potential pairPotential
  ring

/-- Converse: any two-term ansatz with `A, B > 0` is an `ε, σ` potential,
    with well depth `ε = B²/(4A)` and zero-crossing `σ = (A/B)^(1/6)`.
    Together with `potential_eq_pairPotential`, the two parameterizations
    describe exactly the same family. -/
theorem pairPotential_eq_potential {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (r : ℝ) :
    pairPotential A B r =
      potential (B ^ 2 / (4 * A)) ((A / B) ^ (1 / 6 : ℝ)) r := by
  have hAB : (0 : ℝ) < A / B := div_pos hA hB
  have hσ6 : ((A / B) ^ (1 / 6 : ℝ)) ^ 6 = A / B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hAB.le]
    norm_num
  have hσ12 : ((A / B) ^ (1 / 6 : ℝ)) ^ 12 = (A / B) ^ 2 := by
    have : ((A / B) ^ (1 / 6 : ℝ)) ^ 12 = (((A / B) ^ (1 / 6 : ℝ)) ^ 6) ^ 2 := by ring
    rw [this, hσ6]
  rw [potential_eq_pairPotential]
  unfold pairPotential
  congr 1
  · congr 1
    rw [hσ12]
    field_simp
  · congr 1
    rw [hσ6]
    field_simp

/-- The potential crosses zero at `r = σ`. -/
theorem potential_sigma {ε σ : ℝ} (hσ : σ ≠ 0) :
    potential ε σ σ = 0 := by
  simp [potential, hσ]

/-- Completing the square in `u = (σ/r)⁶`: `V + ε = 4ε(u - 1/2)²`. -/
theorem potential_add_eps (ε σ r : ℝ) :
    potential ε σ r + ε = 4 * ε * ((σ / r) ^ 6 - 1 / 2) ^ 2 := by
  unfold potential
  ring

/-- The well depth is a global lower bound: `V(r) ≥ -ε` for all `r`. -/
theorem neg_eps_le_potential {ε σ r : ℝ} (hε : 0 < ε) :
    -ε ≤ potential ε σ r := by
  have h := potential_add_eps ε σ r
  have hsq : 0 ≤ 4 * ε * ((σ / r) ^ 6 - 1 / 2) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- The bound is attained exactly when `(σ/r)⁶ = 1/2`. -/
theorem potential_eq_neg_eps_iff {ε σ r : ℝ} (hε : 0 < ε) :
    potential ε σ r = -ε ↔ (σ / r) ^ 6 = 1 / 2 := by
  have h := potential_add_eps ε σ r
  constructor
  · intro hV
    have : ((σ / r) ^ 6 - 1 / 2) ^ 2 = 0 := by
      have h4 : (4 * ε) ≠ 0 := by positivity
      rw [hV] at h
      exact (mul_eq_zero.mp (by linarith [h])).resolve_left h4
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  · intro hu
    rw [hu] at h
    simp at h
    linarith

/-- At `r = 2^(1/6)σ` we indeed have `(σ/r)⁶ = 1/2`. -/
theorem sigma_div_rEq_pow_six {σ : ℝ} (hσ : 0 < σ) :
    (σ / rEq σ) ^ 6 = 1 / 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hdiv : σ / rEq σ = ((2 : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
    unfold rEq
    field_simp
  rw [hdiv, inv_pow, hpow]
  norm_num

/-- Classical dimer: equilibrium bond length `2^(1/6)σ`,
    potential energy `-ε` there (dissociation energy `ε`). -/
theorem potential_rEq {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    potential ε σ (rEq σ) = -ε :=
  (potential_eq_neg_eps_iff hε).mpr (sigma_div_rEq_pow_six hσ)

/-- The force vanishes exactly at the potential minimum. -/
theorem force_eq_zero_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    force ε σ r = 0 ↔ (σ / r) ^ 6 = 1 / 2 := by
  have hu : (0 : ℝ) < (σ / r) ^ 6 := by positivity
  unfold force
  constructor
  · intro hF
    have h1 : 2 * (σ / r) ^ 12 - (σ / r) ^ 6 = 0 := by
      have h24 : (24 * ε / r) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hF).resolve_left h24
    have h2 : (σ / r) ^ 6 * (2 * (σ / r) ^ 6 - 1) = 0 := by
      have : (σ / r) ^ 12 = ((σ / r) ^ 6) ^ 2 := by ring
      rw [this] at h1
      linarith [h1]
    have h3 : 2 * (σ / r) ^ 6 - 1 = 0 :=
      (mul_eq_zero.mp h2).resolve_left hu.ne'
    linarith
  · intro hu6
    have : (σ / r) ^ 12 = ((σ / r) ^ 6) ^ 2 := by ring
    rw [this, hu6]
    norm_num

/-- Inside the equilibrium separation the force is repulsive;
    outside it is attractive. Stated via `u = (σ/r)⁶` vs `1/2`. -/
theorem force_pos_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    0 < force ε σ r ↔ 1 / 2 < (σ / r) ^ 6 := by
  have hu : (0 : ℝ) < (σ / r) ^ 6 := by positivity
  have h12 : (σ / r) ^ 12 = ((σ / r) ^ 6) ^ 2 := by ring
  unfold force
  rw [h12]
  constructor
  · intro hF
    by_contra hle
    push Not at hle
    have hterm : 2 * ((σ / r) ^ 6) ^ 2 - (σ / r) ^ 6 ≤ 0 := by
      nlinarith [hu, hle]
    have hpre : (0 : ℝ) < 24 * ε / r := by positivity
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hpre.le hterm) hF
  · intro hgt
    have hterm : 0 < 2 * ((σ / r) ^ 6) ^ 2 - (σ / r) ^ 6 := by
      nlinarith [hu, hgt]
    positivity

/-- The force really is `-dV/dr` (for `r ≠ 0`). -/
theorem hasDerivAt_potential {ε σ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (potential ε σ) (-force ε σ r) r := by
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have h6 : HasDerivAt (fun x : ℝ => (σ / x) ^ 6)
      (6 * (σ / r) ^ 5 * (σ * -(r ^ 2)⁻¹)) r := by
    have hdiv : HasDerivAt (fun x : ℝ => σ / x) (σ * -(r ^ 2)⁻¹) r := by
      simpa [div_eq_mul_inv] using hinv.const_mul σ
    exact hdiv.pow 6
  have h12 : HasDerivAt (fun x : ℝ => (σ / x) ^ 12)
      (12 * (σ / r) ^ 11 * (σ * -(r ^ 2)⁻¹)) r := by
    have hdiv : HasDerivAt (fun x : ℝ => σ / x) (σ * -(r ^ 2)⁻¹) r := by
      simpa [div_eq_mul_inv] using hinv.const_mul σ
    exact hdiv.pow 12
  have h : HasDerivAt (fun x : ℝ => 4 * ε * ((σ / x) ^ 12 - (σ / x) ^ 6))
      (4 * ε * (12 * (σ / r) ^ 11 * (σ * -(r ^ 2)⁻¹)
        - 6 * (σ / r) ^ 5 * (σ * -(r ^ 2)⁻¹))) r :=
    HasDerivAt.const_mul (4 * ε) (HasDerivAt.sub h12 h6)
  unfold potential force
  convert h using 1
  field_simp
  ring

end ChemPlayground.LennardJones
