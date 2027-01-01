/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Catalysis.MultiOccupancy
import Lean4chemistry.Foundations.ChemistryTypes
import Lean4chemistry.Foundations.Graphs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Typed gas-surface states

A gas-surface state keeps gas-phase counts and multispecies surface
occupancies together. Adsorption and desorption are legal transitions with
an explicit donor or surface-occupancy precondition.
-/

namespace Lean4Chemistry.Catalysis.PhaseState

open Lean4Chemistry.Catalysis.MultiOccupancy
open Lean4Chemistry.Foundations.Graphs
open Lean4Chemistry.Foundations.ChemistryTypes

variable {V A : Type} [Fintype V] [DecidableEq V]
  [Fintype A] [DecidableEq A]

abbrev GasCounts (A : Type) := A → ℕ

structure SurfaceState where
  gas : GasCounts A
  surface : SiteOccupancy V A
  capacity : V → ℕ

def totalGas (s : SurfaceState (V := V) (A := A)) : ℕ :=
  ∑ a, s.gas a

def totalMaterial (s : SurfaceState (V := V) (A := A)) : ℕ :=
  totalGas s + totalSpecies s.surface

def gasRemove (g : GasCounts A) (a : A) : GasCounts A :=
  fun b => if b = a then g b - 1 else g b

def gasAdd (g : GasCounts A) (a : A) : GasCounts A :=
  fun b => if b = a then g b + 1 else g b

def surfaceAdd (h : SiteOccupancy V A) (u : V) (a : A) : SiteOccupancy V A :=
  fun p => if p = (u, a) then h p + 1 else h p

def surfaceRemove (h : SiteOccupancy V A) (u : V) (a : A) : SiteOccupancy V A :=
  fun p => if p = (u, a) then h p - 1 else h p

def canAdsorb (s : SurfaceState (V := V) (A := A)) (u : V) (a : A) : Prop :=
  0 < s.gas a ∧ siteLoad s.surface u < s.capacity u

def canDesorb (s : SurfaceState (V := V) (A := A)) (u : V) (a : A) : Prop :=
  0 < s.surface (u, a)

def adsorb (s : SurfaceState (V := V) (A := A)) (u : V) (a : A) :
    SurfaceState (V := V) (A := A) :=
  { s with
    gas := gasRemove s.gas a
    surface := surfaceAdd s.surface u a }

def desorb (s : SurfaceState (V := V) (A := A)) (u : V) (a : A) :
    SurfaceState (V := V) (A := A) :=
  { s with
    gas := gasAdd s.gas a
    surface := surfaceRemove s.surface u a }

theorem gasRemove_total (g : GasCounts A) (a : A) (hpos : 0 < g a) :
    (∑ b, gasRemove g a b) = (∑ b, g b) - 1 := by
  have hmem : a ∈ (Finset.univ : Finset A) := Finset.mem_univ a
  have hpart : ∀ b ∈ Finset.univ.erase a, gasRemove g a b = g b := by
    intro b hb
    simp [gasRemove, Finset.ne_of_mem_erase hb]
  rw [← Finset.add_sum_erase _ _ hmem]
  have ha : gasRemove g a a = g a - 1 := by simp [gasRemove]
  rw [ha]
  rw [Finset.sum_congr rfl (fun b hb => hpart b hb)]
  have hsum : (∑ b, g b) = g a + (Finset.univ.erase a).sum g := by
    rw [← Finset.add_sum_erase _ _ hmem]
  rw [hsum]
  have heta : (∑ b ∈ Finset.univ.erase a, g b) = (Finset.univ.erase a).sum g := rfl
  rw [heta]
  omega

theorem gasAdd_total (g : GasCounts A) (a : A) :
    (∑ b, gasAdd g a b) = (∑ b, g b) + 1 := by
  have hmem : a ∈ (Finset.univ : Finset A) := Finset.mem_univ a
  have hpart : ∀ b ∈ Finset.univ.erase a, gasAdd g a b = g b := by
    intro b hb
    simp [gasAdd, Finset.ne_of_mem_erase hb]
  rw [← Finset.add_sum_erase _ _ hmem]
  have ha : gasAdd g a a = g a + 1 := by simp [gasAdd]
  rw [ha, Finset.sum_congr rfl (fun b hb => hpart b hb)]
  have hsum : (∑ b, g b) = g a + (Finset.univ.erase a).sum g := by
    rw [← Finset.add_sum_erase _ _ hmem]
  rw [hsum]
  have heta : (∑ b ∈ Finset.univ.erase a, g b) = (Finset.univ.erase a).sum g := rfl
  rw [heta]
  omega

theorem surfaceAdd_total (h : SiteOccupancy V A) (u : V) (a : A) :
    totalSpecies (surfaceAdd h u a) = totalSpecies h + 1 := by
  have hmem : (u, a) ∈ (Finset.univ : Finset (V × A)) := Finset.mem_univ (u, a)
  have hpart : ∀ p ∈ Finset.univ.erase (u, a),
      surfaceAdd h u a p = h p := by
    intro p hp
    simp [surfaceAdd, Finset.ne_of_mem_erase hp]
  unfold totalSpecies
  rw [← Finset.add_sum_erase _ _ hmem]
  have ha : surfaceAdd h u a (u, a) = h (u, a) + 1 := by simp [surfaceAdd]
  rw [ha, Finset.sum_congr rfl (fun p hp => hpart p hp)]
  have hsum : (∑ p, h p) = h (u, a) + (Finset.univ.erase (u, a)).sum h := by
    rw [← Finset.add_sum_erase _ _ hmem]
  rw [hsum]
  have heta : (∑ p ∈ Finset.univ.erase (u, a), h p) =
      (Finset.univ.erase (u, a)).sum h := rfl
  rw [heta]
  omega

theorem surfaceRemove_total (h : SiteOccupancy V A) (u : V) (a : A)
    (hpos : 0 < h (u, a)) :
    totalSpecies (surfaceRemove h u a) = totalSpecies h - 1 := by
  have hmem : (u, a) ∈ (Finset.univ : Finset (V × A)) :=
    Finset.mem_univ (u, a)
  have hpart : ∀ p ∈ Finset.univ.erase (u, a),
      surfaceRemove h u a p = h p := by
    intro p hp
    simp [surfaceRemove, Finset.ne_of_mem_erase hp]
  unfold totalSpecies
  rw [← Finset.add_sum_erase _ _ hmem]
  have ha : surfaceRemove h u a (u, a) = h (u, a) - 1 := by
    simp [surfaceRemove]
  rw [ha]
  rw [Finset.sum_congr rfl (fun p hp => hpart p hp)]
  have hsum : (∑ p, h p) = h (u, a) + (Finset.univ.erase (u, a)).sum h := by
    rw [← Finset.add_sum_erase _ _ hmem]
  rw [hsum]
  have heta : (∑ p ∈ Finset.univ.erase (u, a), h p) =
      (Finset.univ.erase (u, a)).sum h := rfl
  rw [heta]
  omega

omit [Fintype V] in
theorem siteLoad_surfaceAdd (h : SiteOccupancy V A) (u : V) (a : A) :
    siteLoad (surfaceAdd h u a) u = siteLoad h u + 1 := by
  have hpart : ∀ b : A,
      surfaceAdd h u a (u, b) = h (u, b) + (if b = a then (1 : ℕ) else 0) := by
    intro b
    by_cases hba : b = a <;> simp [surfaceAdd, hba]
  unfold siteLoad
  rw [Finset.sum_congr rfl (fun b _ => hpart b), Finset.sum_add_distrib]
  simp

omit [Fintype V] in
theorem adsorb_capacity_at (s : SurfaceState (V := V) (A := A))
    (u : V) (a : A) (hlegal : canAdsorb s u a) :
    siteLoad (adsorb s u a).surface u ≤ s.capacity u := by
  change siteLoad (surfaceAdd s.surface u a) u ≤ s.capacity u
  rw [siteLoad_surfaceAdd]
  have hcap : siteLoad s.surface u < s.capacity u := hlegal.2
  omega

def surfaceExchange (h : SiteOccupancy V A) (u : V) (source target : A) :
    SiteOccupancy V A :=
  surfaceAdd (surfaceRemove h u source) u target

def canExchange (s : SurfaceState (V := V) (A := A))
    (u : V) (source target : A) : Prop :=
  source ≠ target ∧ 0 < s.surface (u, source)

def exchange (s : SurfaceState (V := V) (A := A))
    (u : V) (source target : A) : SurfaceState (V := V) (A := A) :=
  { s with surface := surfaceExchange s.surface u source target }

theorem surfaceExchange_total (h : SiteOccupancy V A) (u : V)
    (source target : A) (hpos : 0 < h (u, source)) :
    totalSpecies (surfaceExchange h u source target) = totalSpecies h := by
  unfold surfaceExchange
  rw [surfaceAdd_total, surfaceRemove_total h u source hpos]
  have hsum : totalSpecies h = h (u, source) +
      (Finset.univ.erase (u, source)).sum h := by
    unfold totalSpecies
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (u, source))]
  have htotal : 0 < totalSpecies h := by
    rw [hsum]
    omega
  omega

theorem exchange_conserves (s : SurfaceState (V := V) (A := A))
    (u : V) (source target : A) (hlegal : canExchange s u source target) :
    totalMaterial (exchange s u source target) = totalMaterial s := by
  unfold totalMaterial exchange
  change (∑ b, s.gas b) + totalSpecies (surfaceExchange s.surface u source target) =
    (∑ b, s.gas b) + totalSpecies s.surface
  rw [surfaceExchange_total s.surface u source target hlegal.2]

theorem adsorb_conserves (s : SurfaceState (V := V) (A := A))
    (u : V) (a : A) (hlegal : canAdsorb s u a) :
    totalMaterial (adsorb s u a) = totalMaterial s := by
  unfold totalMaterial
  change (∑ b, gasRemove s.gas a b) + totalSpecies (surfaceAdd s.surface u a)
      = (∑ b, s.gas b) + (∑ p, s.surface p)
  rw [gasRemove_total s.gas a hlegal.1,
    surfaceAdd_total s.surface u a]
  change ((∑ b, s.gas b) - 1) + ((∑ p, s.surface p) + 1) =
    (∑ b, s.gas b) + (∑ p, s.surface p)
  have hgas : (∑ b, s.gas b) = s.gas a + (Finset.univ.erase a).sum s.gas := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hgas_pos : 0 < ∑ b, s.gas b := by
    rw [hgas]
    have hga : 0 < s.gas a := hlegal.1
    omega
  simp only [hgas]
  omega

theorem desorb_conserves (s : SurfaceState (V := V) (A := A))
    (u : V) (a : A) (hlegal : canDesorb s u a) :
    totalMaterial (desorb s u a) = totalMaterial s := by
  unfold totalMaterial
  change (∑ b, gasAdd s.gas a b) + totalSpecies (surfaceRemove s.surface u a)
      = (∑ b, s.gas b) + (∑ p, s.surface p)
  rw [gasAdd_total s.gas a,
    surfaceRemove_total s.surface u a hlegal]
  change ((∑ b, s.gas b) + 1) + ((∑ p, s.surface p) - 1) =
    (∑ b, s.gas b) + (∑ p, s.surface p)
  have hgas : (∑ b, s.gas b) = s.gas a + (Finset.univ.erase a).sum s.gas := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp only [hgas]
  have hsurface : (∑ p, s.surface p) = s.surface (u, a) +
      (Finset.univ.erase (u, a)).sum s.surface := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (u, a))]
  have hsurface_pos : 0 < ∑ p, s.surface p := by
    rw [hsurface]
    have hsp : 0 < s.surface (u, a) := hlegal
    omega
  simp only [hsurface]
  omega

/- Graph diffusion reuses the same legal species-move predicate as spillover. -/
def canDiffuse {T : Type} (G : SiteGraph V T)
    (s : SurfaceState (V := V) (A := A)) (u v : V) (a : A) : Prop :=
  LegalSpeciesMove G s.capacity s.surface u v a

def diffuse (s : SurfaceState (V := V) (A := A)) (u v : V) (a : A) :
    SurfaceState (V := V) (A := A) :=
  { s with surface := moveSpecies s.surface u v a }

theorem diffuse_conserves {T : Type} (G : SiteGraph V T)
    (s : SurfaceState (V := V) (A := A)) (u v : V) (a : A)
    (hlegal : canDiffuse G s u v a) :
    totalMaterial (diffuse s u v a) = totalMaterial s := by
  unfold totalMaterial diffuse canDiffuse at *
  change totalGas s + totalSpecies (moveSpecies s.surface u v a) =
    totalGas s + totalSpecies s.surface
  rw [legal_moveSpecies_total G s.capacity s.surface u v a hlegal]

theorem diffuse_destination_capacity {T : Type} (G : SiteGraph V T)
    (s : SurfaceState (V := V) (A := A)) (u v : V) (a : A)
    (hlegal : canDiffuse G s u v a) :
    siteLoad (diffuse s u v a).surface v ≤ s.capacity v := by
  unfold diffuse canDiffuse at *
  exact legal_moveSpecies_destination_bounded G s.capacity s.surface u v a hlegal

theorem diffuse_preserves_capacity {T : Type} (G : SiteGraph V T)
    (s : SurfaceState (V := V) (A := A)) (u v : V) (a : A)
    (hbounded : SiteBounded s.capacity s.surface)
    (hlegal : canDiffuse G s u v a) :
    SiteBounded s.capacity (diffuse s u v a).surface := by
  unfold diffuse canDiffuse at *
  exact legal_moveSpecies_bounded G s.capacity s.surface u v a hbounded hlegal

/- A defect transition disables an empty site by setting its capacity to zero. -/
def canDeactivateSite (s : SurfaceState (V := V) (A := A)) (u : V) : Prop :=
  siteLoad s.surface u = 0

def deactivateSite (s : SurfaceState (V := V) (A := A)) (u : V) :
    SurfaceState (V := V) (A := A) :=
  { s with
    capacity := fun v => if v = u then 0 else s.capacity v }

omit [DecidableEq A] in
theorem deactivateSite_conserves (s : SurfaceState (V := V) (A := A)) (u : V)
    (_hlegal : canDeactivateSite s u) :
    totalMaterial (deactivateSite s u) = totalMaterial s := by
  rfl

omit [Fintype V] [DecidableEq A] in
theorem deactivateSite_preserves_capacity
    (s : SurfaceState (V := V) (A := A)) (u : V)
    (hbounded : SiteBounded s.capacity s.surface)
    (hlegal : canDeactivateSite s u) :
    SiteBounded (deactivateSite s u).capacity (deactivateSite s u).surface := by
  intro v
  by_cases hv : v = u
  · subst v
    simpa [deactivateSite] using (le_of_eq hlegal)
  · simpa only [deactivateSite, hv, ite_false] using hbounded v

end Lean4Chemistry.Catalysis.PhaseState

