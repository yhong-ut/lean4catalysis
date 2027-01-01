/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Foundations.Graphs
import Lean4chemistry.Catalysis.PhaseState
import Mathlib.Tactic

/-!
# Vacancy defects on typed site graphs

A vacancy is represented by disabling the vertex's incident edges while
retaining the ambient vertex type. This is convenient for fixed-size finite
models and makes locality explicit.
-/

namespace Lean4Chemistry.Catalysis.GraphDefects

open Lean4Chemistry.Foundations.Graphs

variable {V T : Type} [Fintype V] [DecidableEq V]
variable {A : Type} [Fintype A] [DecidableEq A]

def vacancyEdge (G : SiteGraph V T) (w u v : V) : Bool :=
  if u = w ∨ v = w then false else G.edge u v

def withVacancy (G : SiteGraph V T) (w : V) : SiteGraph V T where
  edge := vacancyEdge G w
  siteType := G.siteType
  symmetric := by
    intro u v
    by_cases huw : u = w
    · simp [vacancyEdge, huw]
    · by_cases hvw : v = w
      · simp [vacancyEdge, hvw]
      · simp [vacancyEdge, huw, hvw, G.symmetric]
  loopless := by
    intro u
    by_cases huw : u = w
    · simp [vacancyEdge, huw]
    · simp [vacancyEdge, G.loopless]

theorem vacancy_adjacent_iff (G : SiteGraph V T) (w u v : V) :
    Adjacent (withVacancy G w) u v ↔
      u ≠ w ∧ v ≠ w ∧ Adjacent G u v := by
  by_cases huw : u = w
  · simp [Adjacent, withVacancy, vacancyEdge, huw]
  · by_cases hvw : v = w
    · simp [Adjacent, withVacancy, vacancyEdge, hvw]
    · simp [withVacancy, vacancyEdge, huw, hvw, Adjacent]

theorem vacancy_far_edge_unchanged (G : SiteGraph V T) (w u v : V)
    (huw : u ≠ w) (hvw : v ≠ w) :
    (withVacancy G w).edge u v = G.edge u v := by
  simp [withVacancy, vacancyEdge, huw, hvw]

theorem vacancy_incident_edge_removed (G : SiteGraph V T) (w v : V) :
    ¬ Adjacent (withVacancy G w) w v := by
  intro h
  exact (vacancy_adjacent_iff G w w v).mp h |>.1 rfl

theorem vacancy_siteType_unchanged (G : SiteGraph V T) (w : V) (u : V) :
    (withVacancy G w).siteType u = G.siteType u := rfl

/- A graph and gas-surface occupancy state kept together for defect events. -/
structure SurfaceDefectState (V A T : Type) [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] where
  graph : SiteGraph V T
  phase : Lean4Chemistry.Catalysis.PhaseState.SurfaceState (V := V) (A := A)

def canApplyVacancy (s : SurfaceDefectState V A T) (w : V) : Prop :=
  Lean4Chemistry.Catalysis.PhaseState.canDeactivateSite s.phase w

def applyVacancy (s : SurfaceDefectState V A T) (w : V) : SurfaceDefectState V A T :=
  { graph := withVacancy s.graph w
    phase := Lean4Chemistry.Catalysis.PhaseState.deactivateSite s.phase w }

theorem applyVacancy_material_conserves (s : SurfaceDefectState V A T) (w : V)
    (hlegal : canApplyVacancy s w) :
    Lean4Chemistry.Catalysis.PhaseState.totalMaterial
        (applyVacancy s w).phase =
      Lean4Chemistry.Catalysis.PhaseState.totalMaterial s.phase := by
  exact Lean4Chemistry.Catalysis.PhaseState.deactivateSite_conserves s.phase w hlegal

theorem applyVacancy_capacity_preserves (s : SurfaceDefectState V A T) (w : V)
    (hbounded : Lean4Chemistry.Catalysis.MultiOccupancy.SiteBounded
      s.phase.capacity s.phase.surface)
    (hlegal : canApplyVacancy s w) :
    Lean4Chemistry.Catalysis.MultiOccupancy.SiteBounded
      (applyVacancy s w).phase.capacity (applyVacancy s w).phase.surface := by
  exact Lean4Chemistry.Catalysis.PhaseState.deactivateSite_preserves_capacity
    s.phase w hbounded hlegal

theorem applyVacancy_incident_edge_removed (s : SurfaceDefectState V A T)
    (w v : V) :
    ¬ Adjacent (applyVacancy s w).graph w v := by
  exact vacancy_incident_edge_removed s.graph w v

end Lean4Chemistry.Catalysis.GraphDefects

