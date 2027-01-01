/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Catalysis.Spillover
import Lean4chemistry.Catalysis.ElementarySteps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Phase 4 (continued): adsorption and desorption

A surface in contact with a gas reservoir: the state pairs a gas-phase
count with the per-site surface occupancy. Adsorption moves one H from
gas to a site; desorption moves it back; surface hops reuse spillover.

Theorems: each transition preserves the gas + surface total, and every
valid path (gas/surface exchanges and hops) does too.
-/

namespace Lean4Chemistry.Catalysis.Adsorption

open Lean4Chemistry.Catalysis.Spillover

variable {V : ℕ}

/-- Gas + surface state: free count paired with per-site occupancy. -/
abbrev GasState (V : ℕ) := ℕ × Occupancy V

/-- Total hydrogen: gas plus surface. -/
def total (s : GasState V) : ℕ :=
  s.1 + ∑ x, s.2 x

/-- Adsorb one H from gas onto site `u`. -/
def adsorb (s : GasState V) (u : Fin V) : GasState V :=
  (s.1 - 1, fun x => if x = u then s.2 x + 1 else s.2 x)

/-- Desorb one H from site `u` back to gas. -/
def desorb (s : GasState V) (u : Fin V) : GasState V :=
  (s.1 + 1, fun x => if x = u then s.2 x - 1 else s.2 x)

/-- Adsorption preserves the total (needs gas available). -/
theorem adsorb_total (s : GasState V) (u : Fin V) (hg : 0 < s.1) :
    total (adsorb s u) = total s := by
  have h1 : (adsorb s u).1 = s.1 - 1 := rfl
  have hsplit : ∀ x : Fin V,
      (adsorb s u).2 x = s.2 x + (if x = u then (1 : ℕ) else 0) := by
    intro x
    unfold adsorb
    by_cases hxu : x = u <;> simp [hxu]
  have hind : (∑ x : Fin V, (if x = u then (1 : ℕ) else 0)) = 1 := by
    simp [Finset.mem_univ]
  unfold total
  rw [h1, Finset.sum_congr rfl (fun x _ => hsplit x),
    Finset.sum_add_distrib, hind]
  omega

/-- Desorption preserves the total (needs a surface H to release). -/
theorem desorb_total (s : GasState V) (u : Fin V) (hpos : 0 < s.2 u) :
    total (desorb s u) = total s := by
  have h1 : (desorb s u).1 = s.1 + 1 := rfl
  have hmu : (desorb s u).2 u = s.2 u - 1 := by
    unfold desorb
    simp
  have hsplit : ∀ x : Fin V, x ≠ u → (desorb s u).2 x = s.2 x := by
    intro x hxu
    unfold desorb
    simp [hxu]
  unfold total
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hmu,
    Finset.sum_congr rfl (fun x hx => hsplit x (Finset.ne_of_mem_erase hx)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have heta : (∑ x ∈ Finset.univ.erase u, s.2 x)
      = (Finset.univ.erase u).sum s.2 := rfl
  rw [heta]
  omega

/-- Elementary surface events: adsorb, desorb, or surface hop. -/
inductive AdsStep (V : ℕ) : Type
  | ads : Fin V → AdsStep V
  | des : Fin V → AdsStep V
  | hop : Fin V → Fin V → AdsStep V

/-- Run a whole event sequence in order. -/
def runAds : GasState V → List (AdsStep V) → GasState V
  | s, [] => s
  | s, .ads u :: rest => runAds (adsorb s u) rest
  | s, .des u :: rest => runAds (desorb s u) rest
  | s, .hop u v :: rest => runAds (s.1, migrate s.2 u v) rest

/-- When each event in a sequence is legal, the whole sequence is. -/
inductive ValidAds : GasState V → List (AdsStep V) → Prop
  | nil (s) : ValidAds s []
  | ads (s u rest) (hg : 0 < s.1) (t : ValidAds (adsorb s u) rest) :
      ValidAds s (.ads u :: rest)
  | des (s u rest) (hpos : 0 < s.2 u) (t : ValidAds (desorb s u) rest) :
      ValidAds s (.des u :: rest)
  | hop (s u v rest) (hne : u ≠ v) (hpos : 0 < s.2 u)
      (t : ValidAds (s.1, migrate s.2 u v) rest) :
      ValidAds s (.hop u v :: rest)

/-- A valid event sequence preserves total hydrogen. -/
theorem runAds_conserves (s : GasState V) (path : List (AdsStep V))
    (hv : ValidAds s path) :
    total (runAds s path) = total s := by
  induction hv with
  | nil => rfl
  | ads s u rest hg t ih =>
    simp only [runAds]
    exact ih.trans (adsorb_total s u hg)
  | des s u rest hpos t ih =>
    simp only [runAds]
    exact ih.trans (desorb_total s u hpos)
  | hop s u v rest hne hpos t ih =>
    simp only [runAds]
    have hhop : total (s.1, migrate s.2 u v) = total s := by
      change s.1 + ∑ x, migrate s.2 u v x = s.1 + ∑ x, s.2 x
      rw [total_migrate s.2 u v hne hpos]
    exact ih.trans hhop

/-!
## Bridge to generic elementary steps

The legacy gas-plus-surface path API remains available, while each event can
also be represented by the generic `ElementaryStep` mechanism interface.
-/

def adsorptionElementaryStep (event : AdsStep V) :
    Lean4Chemistry.Catalysis.ElementarySteps.ElementaryStep (GasState V) total where
  legal := fun s => match event with
    | .ads _ => 0 < s.1
    | .des u => 0 < s.2 u
    | .hop u v => u ≠ v ∧ 0 < s.2 u
  next := fun s => match event with
    | .ads u => adsorb s u
    | .des u => desorb s u
    | .hop u v => (s.1, migrate s.2 u v)
  preserve := by
    intro s h
    cases event with
    | ads u => exact adsorb_total s u h
    | des u => exact desorb_total s u h
    | hop u v =>
      exact congrArg (fun n => s.1 + n) (total_migrate s.2 u v h.1 h.2)

def adsorptionPathSteps (path : List (AdsStep V)) :
    List (Lean4Chemistry.Catalysis.ElementarySteps.ElementaryStep (GasState V) total) :=
  path.map adsorptionElementaryStep

theorem runAds_eq_elementaryRun (s : GasState V) (path : List (AdsStep V)) :
    runAds s path =
      Lean4Chemistry.Catalysis.ElementarySteps.run (adsorptionPathSteps path) s := by
  induction path generalizing s with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | ads u =>
      simp only [runAds, adsorptionPathSteps, List.map_cons,
        Lean4Chemistry.Catalysis.ElementarySteps.run]
      exact ih (adsorb s u)
    | des u =>
      simp only [runAds, adsorptionPathSteps, List.map_cons,
        Lean4Chemistry.Catalysis.ElementarySteps.run]
      exact ih (desorb s u)
    | hop u v =>
      simp only [runAds, adsorptionPathSteps, List.map_cons,
        Lean4Chemistry.Catalysis.ElementarySteps.run]
      exact ih (s.1, migrate s.2 u v)

theorem validAds_to_validPath (s : GasState V) (path : List (AdsStep V))
    (hvalid : ValidAds s path) :
    Lean4Chemistry.Catalysis.ElementarySteps.ValidPath s
      (adsorptionPathSteps path) := by
  induction path generalizing s with
  | nil => exact Lean4Chemistry.Catalysis.ElementarySteps.ValidPath.nil _
  | cons event rest ih =>
    cases event with
    | ads u =>
      cases hvalid with
      | ads s u rest hg tail =>
        apply Lean4Chemistry.Catalysis.ElementarySteps.ValidPath.cons s
          (adsorptionElementaryStep (.ads u)) (adsorptionPathSteps rest)
        · exact hg
        · exact ih (adsorb s u) tail
    | des u =>
      cases hvalid with
      | des s u rest hp tail =>
        apply Lean4Chemistry.Catalysis.ElementarySteps.ValidPath.cons s
          (adsorptionElementaryStep (.des u)) (adsorptionPathSteps rest)
        · exact hp
        · exact ih (desorb s u) tail
    | hop u v =>
      cases hvalid with
      | hop s u v rest hne hp tail =>
        apply Lean4Chemistry.Catalysis.ElementarySteps.ValidPath.cons s
          (adsorptionElementaryStep (.hop u v)) (adsorptionPathSteps rest)
        · exact ⟨hne, hp⟩
        · exact ih (s.1, migrate s.2 u v) tail

end Lean4Chemistry.Catalysis.Adsorption
