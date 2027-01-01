/-
Copyright (c) 2026 yhong-ut. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yhong-ut
-/

import Lean4catalysis.Catalysis.Defects
import Lean4catalysis.Foundations.Graphs
import Mathlib.Tactic

/-!
# Graph representation of the one-dimensional surface prototype

The original surface model uses `Fin N` together with a proposition
`isNeighbor`.  This file embeds that model into the general typed graph
interface, so later catalysts can replace the chain without changing the
occupancy and mechanism APIs.
-/

namespace Lean4Catalysis.Catalysis.SurfaceGraph

open Lean4Catalysis.Catalysis.Defects
open Lean4Catalysis.Catalysis.SurfaceSites
open Lean4Catalysis.Foundations.Graphs

variable {N p : ℕ}

def chainEdge (N : ℕ) (i j : Fin N) : Bool :=
  if isNeighbor N i j then true else false

theorem isNeighbor_symm (N : ℕ) {i j : Fin N} :
    isNeighbor N i j → isNeighbor N j i := by
  intro h
  exact ⟨Ne.symm h.1, Or.symm h.2⟩

theorem chainEdge_symmetric (N : ℕ) (i j : Fin N) :
    chainEdge N i j = chainEdge N j i := by
  by_cases h : isNeighbor N i j
  · have h' : isNeighbor N j i := isNeighbor_symm N h
    simp [chainEdge, h, h']
  · have h' : ¬ isNeighbor N j i := by
      intro hji
      exact h (isNeighbor_symm N hji)
    simp [chainEdge, h, h']

def chainGraph (N p : ℕ) (hp : 0 < p) : SiteGraph (Fin N) (Fin p) where
  edge := chainEdge N
  siteType := siteType hp
  symmetric := chainEdge_symmetric N
  loopless := by
    intro i
    simp [chainEdge, isNeighbor]

theorem chainGraph_adjacent_iff (hp : 0 < p) (i j : Fin N) :
    Adjacent (chainGraph N p hp) i j ↔ isNeighbor N i j := by
  unfold Adjacent chainGraph chainEdge
  by_cases h : isNeighbor N i j <;> simp [h]

theorem chainGraph_siteType (hp : 0 < p) (i : Fin N) :
    (chainGraph N p hp).siteType i = siteType hp i := rfl

theorem chainGraph_no_self (hp : 0 < p) (i : Fin N) :
    ¬ Adjacent (chainGraph N p hp) i i := by
  exact not_adjacent_self (chainGraph N p hp) i

end Lean4Catalysis.Catalysis.SurfaceGraph
