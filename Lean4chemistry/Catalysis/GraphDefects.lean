import Lean4chemistry.Foundations.Graphs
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

end Lean4Chemistry.Catalysis.GraphDefects

