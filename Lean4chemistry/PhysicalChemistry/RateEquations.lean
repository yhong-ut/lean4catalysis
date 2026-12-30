import Lean4chemistry.Foundations.ReactionNetworks
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Phase 2 (continued): rate equations over networks

The textbook rate law `dC/dt = Σⱼ νᵢⱼ rⱼ`: with per-step rates, each
species' net production rate is the extent-and-rate-weighted sum of
stoichiometric coefficients. Two consequences: zero rates mean a
stationary state, and balanced steps keep every element's total rate
at zero.
-/

namespace Lean4Chemistry.PhysicalChemistry.RateEquations

open Lean4Chemistry.Foundations.Stoichiometry
open Lean4Chemistry.Foundations.ReactionNetworks

variable {E nS : ℕ}

/-- Net production rate per species: `Σⱼ kⱼ rⱼ νⱼ`. -/
def speciesRate (steps : List (Step E nS)) (rate : Step E nS → ℝ)
    (s : Fin nS) : ℝ :=
  (steps.map (fun st => (st.extent : ℝ) * rate st * (st.rxn.net s : ℝ))).sum

/-- Unfolding one step off the front. -/
theorem speciesRate_cons (st : Step E nS) (rest : List (Step E nS))
    (rate : Step E nS → ℝ) (s : Fin nS) :
    speciesRate (st :: rest) rate s
      = (st.extent : ℝ) * rate st * (st.rxn.net s : ℝ)
        + speciesRate rest rate s := by
  simp [speciesRate]

/-- Balanced reactions conserve elements in real coefficients too. -/
theorem balanced_net_zero_real (rxn : Reaction E nS) (h : rxn.balanced)
    (e : Fin E) :
    (∑ s : Fin nS, (rxn.net s : ℝ) * (rxn.comp s e : ℝ)) = 0 := by
  have h0 := Reaction.balanced_net_zero rxn h e
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) h0
  simpa using hcast

/-- Zero rates mean a stationary state. -/
theorem speciesRate_stationary (steps : List (Step E nS))
    (rate : Step E nS → ℝ) :
    (∀ st ∈ steps, rate st = 0) → ∀ s, speciesRate steps rate s = 0 := by
  induction steps with
  | nil => intro _ s; simp [speciesRate]
  | cons st rest ih =>
    intro h s
    have hz : rate st = 0 := h st (by simp)
    have ht : ∀ s, speciesRate rest rate s = 0 :=
      fun s => ih (fun st' hm => h st' (by simp [hm])) s
    rw [speciesRate_cons, hz, mul_zero, zero_mul, zero_add]
    exact ht _

/-- Balanced steps keep every element's total rate at zero. -/
theorem speciesRate_conserves (comp : SpeciesSet E nS)
    (rate : Step E nS → ℝ) (e : Fin E) (steps : List (Step E nS)) :
    (∀ st ∈ steps, st.rxn.balanced) →
    (∀ st ∈ steps, st.rxn.comp = comp) →
    (∑ s, speciesRate steps rate s * (comp s e : ℝ)) = 0 := by
  induction steps with
  | nil => intro _ _; simp [speciesRate]
  | cons st rest ih =>
    intro h hcomp
    have hb : st.rxn.balanced := h st (by simp)
    have ht : ∀ st' ∈ rest, st'.rxn.balanced :=
      fun st' hm => h st' (by simp [hm])
    have hct : ∀ st' ∈ rest, st'.rxn.comp = comp :=
      fun st' hm => hcomp st' (by simp [hm])
    have hc : st.rxn.comp = comp := hcomp st (by simp)
    have hR : (∑ s : Fin nS, (st.rxn.net s : ℝ) * (comp s e : ℝ)) = 0 := by
      have h0 := balanced_net_zero_real st.rxn hb e
      rw [hc] at h0
      exact h0
    have hsplit : ∀ s : Fin nS, speciesRate (st :: rest) rate s * (comp s e : ℝ)
        = (st.extent : ℝ) * rate st * ((st.rxn.net s : ℝ) * (comp s e : ℝ))
          + speciesRate rest rate s * (comp s e : ℝ) := by
      intro s
      simp only [speciesRate_cons]
      ring
    rw [Finset.sum_congr rfl (fun s _ => hsplit s), Finset.sum_add_distrib]
    have hz : (∑ s : Fin nS, (st.extent : ℝ) * rate st
        * ((st.rxn.net s : ℝ) * (comp s e : ℝ))) = 0 := by
      have hterm : ∀ s : Fin nS, (st.extent : ℝ) * rate st
          * ((st.rxn.net s : ℝ) * (comp s e : ℝ))
          = ((st.extent : ℝ) * rate st)
            * ((st.rxn.net s : ℝ) * (comp s e : ℝ)) := by
        intro s
        ring
      rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.mul_sum, hR,
        mul_zero]
    rw [hz, zero_add]
    exact ih ht hct

end Lean4Chemistry.PhysicalChemistry.RateEquations
