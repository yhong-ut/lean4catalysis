/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Foundations.ReactionNetworks
import Lean4chemistry.PhysicalChemistry.Microkinetics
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
open Lean4Chemistry.PhysicalChemistry.Microkinetics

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

/-!
## Bridge to state-dependent rate laws

`speciesRate` predates the microkinetic `RateLaw` API. It is useful for
discrete extent-based examples, while `vectorField` is the interface used by
continuous-time models. The adapter below keeps the old step list and rate
function intact and packages them as a state-independent `RateLaw`.
-/

/-- Package a legacy step list as a microkinetic rate law.

The state argument is intentionally ignored. This records that the legacy
`rate` function is an externally supplied per-step value, rather than a law
depending on concentrations or coverages.
-/
def stepRateLaw (steps : List (Step E nS)) (rate : Step E nS → ℝ) :
    RateLaw nS steps.length :=
  { stoich := fun j s => (steps.get j).extent * (steps.get j).rxn.net s
    rate := fun _ j => rate (steps.get j) }

private theorem sum_get {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    (∑ x : Fin l.length, f (l.get x)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ x : Fin (l.length + 1), f ((a :: l).get x)) = _
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero]
    have htail : (∑ i : Fin l.length, f ((a :: l).get i.succ)) = (l.map f).sum := by
      calc
        _ = ∑ i : Fin l.length, f (l.get i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rfl
        _ = _ := ih
    rw [htail]
    simp

/-- The legacy species rate is the vector field of `stepRateLaw`. -/
theorem speciesRate_eq_vectorField_stepRateLaw
    (steps : List (Step E nS)) (rate : Step E nS → ℝ)
    (c : Concentration nS) (s : Fin nS) :
    vectorField (stepRateLaw steps rate) c s = speciesRate steps rate s := by
  simp only [stepRateLaw, vectorField, speciesRate]
  simp only [Int.cast_mul]
  calc
    (∑ x : Fin steps.length,
        ((steps.get x).extent * (steps.get x).rxn.net s : ℝ) * rate (steps.get x)) =
        (List.map (fun st => ((st.extent * st.rxn.net s : ℤ) : ℝ) * rate st) steps).sum := by
      change (∑ x : Fin steps.length,
        (fun st : Step E nS => (st.extent : ℝ) * (st.rxn.net s : ℝ) * rate st)
          (steps.get x)) = _
      exact (sum_get steps (fun st : Step E nS =>
        (st.extent : ℝ) * (st.rxn.net s : ℝ) * rate st)).trans (by
          apply congrArg List.sum
          apply List.map_congr_left
          intro st hst
          norm_num)
    _ = (List.map (fun st => (st.extent : ℝ) * rate st * (st.rxn.net s : ℝ)) steps).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro st hst
      norm_num
      ring
    _ = _ := rfl

/-- Balanced legacy steps induce a conserved microkinetic weight. -/
theorem stepRateLaw_isConserved (comp : SpeciesSet E nS)
    (steps : List (Step E nS)) (rate : Step E nS → ℝ) (e : Fin E)
    (hbal : ∀ st ∈ steps, st.rxn.balanced)
    (hcomp : ∀ st ∈ steps, st.rxn.comp = comp) :
    IsConserved (stepRateLaw steps rate) (fun s => (comp s e : ℝ)) := by
  intro j
  have hb : (∑ s : Fin nS, ((steps.get j).rxn.net s : ℝ) * (comp s e : ℝ)) = 0 := by
    have h0 := balanced_net_zero_real (steps.get j).rxn
      (hbal _ (List.get_mem steps j)) e
    rw [hcomp _ (List.get_mem steps j)] at h0
    exact h0
  simp only [stepRateLaw]
  simp only [Int.cast_mul]
  calc
    (∑ x, (comp x e : ℝ) *
      (((steps.get j).extent : ℝ) * ((steps.get j).rxn.net x : ℝ))) =
        ∑ x, ((steps.get j).extent : ℝ) *
          (((steps.get j).rxn.net x : ℝ) * (comp x e : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = ((steps.get j).extent : ℝ) *
      (∑ x, ((steps.get j).rxn.net x : ℝ) * (comp x e : ℝ)) := by
      rw [Finset.mul_sum]
    _ = 0 := by rw [hb, mul_zero]

end Lean4Chemistry.PhysicalChemistry.RateEquations
