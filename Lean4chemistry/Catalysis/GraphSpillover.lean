import Lean4chemistry.Catalysis.Occupancy
import Lean4chemistry.Foundations.Graphs
import Mathlib.Tactic

/-!
# Graph-based spillover paths

The original spillover prototype uses an untyped list of donor and receiver
sites. This layer adds a site graph, capacities, and a legality predicate to
every migration in a path.
-/

namespace Lean4Chemistry.Catalysis.GraphSpillover

open Lean4Chemistry.Catalysis.SurfaceOccupancy
open Lean4Chemistry.Foundations.Graphs

variable {V T : Type} [Fintype V] [DecidableEq V]

def runGraphPath (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) : List (V × V) → Occupancy V
  | [] => h
  | (u, v) :: rest => runGraphPath G capacity (move h u v) rest

inductive ValidGraphPath (G : SiteGraph V T) (capacity : V → ℕ) :
    Occupancy V → List (V × V) → Prop
  | nil (h : Occupancy V) : ValidGraphPath G capacity h []
  | cons (h : Occupancy V) (u v : V) (rest : List (V × V))
      (hlegal : LegalMove G capacity h u v)
      (tail : ValidGraphPath G capacity (move h u v) rest) :
      ValidGraphPath G capacity h ((u, v) :: rest)

theorem runGraphPath_conserves (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) (path : List (V × V))
    (hvalid : ValidGraphPath G capacity h path) :
    total (runGraphPath G capacity h path) = total h := by
  induction hvalid with
  | nil => rfl
  | @cons h u v rest hlegal tail ih =>
    simp only [runGraphPath]
    exact ih.trans (legal_move_preserves_total G capacity h u v hlegal)

theorem runGraphPath_bounded (G : SiteGraph V T) (capacity : V → ℕ)
    (h : Occupancy V) (path : List (V × V))
    (hb : Bounded capacity h)
    (hvalid : ValidGraphPath G capacity h path) :
    Bounded capacity (runGraphPath G capacity h path) := by
  induction hvalid with
  | nil => exact hb
  | @cons h u v rest hlegal tail ih =>
    simp only [runGraphPath]
    apply ih
    exact legal_move_preserves_bounded G capacity h u v hb hlegal

end Lean4Chemistry.Catalysis.GraphSpillover

