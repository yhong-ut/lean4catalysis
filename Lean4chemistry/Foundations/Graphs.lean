/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Finite typed site graphs

Surface structures are represented by finite graphs.  Edges are Boolean so
that adjacency is decidable in every model, while symmetry and looplessness
are recorded as graph invariants.
-/

namespace Lean4Chemistry.Foundations.Graphs

variable {V T : Type} [Fintype V] [DecidableEq V]

structure SiteGraph (V T : Type) [Fintype V] [DecidableEq V] where
  edge : V → V → Bool
  siteType : V → T
  symmetric : ∀ u v, edge u v = edge v u
  loopless : ∀ u, edge u u = false

def Adjacent (G : SiteGraph V T) (u v : V) : Prop :=
  G.edge u v = true

instance (G : SiteGraph V T) : DecidableRel (Adjacent G) := by
  intro u v
  unfold Adjacent
  infer_instance

def neighbors (G : SiteGraph V T) (u : V) : Finset V :=
  Finset.univ.filter (fun v => Adjacent G u v)

def degree (G : SiteGraph V T) (u : V) : ℕ :=
  (neighbors G u).card

theorem adjacent_symm (G : SiteGraph V T) {u v : V} :
    Adjacent G u v → Adjacent G v u := by
  intro h
  unfold Adjacent at h ⊢
  rw [G.symmetric]
  exact h

theorem not_adjacent_self (G : SiteGraph V T) (u : V) :
    ¬ Adjacent G u u := by
  intro h
  unfold Adjacent at h
  rw [G.loopless u] at h
  cases h

theorem mem_neighbors_iff (G : SiteGraph V T) (u v : V) :
    v ∈ neighbors G u ↔ Adjacent G u v := by
  simp [neighbors]

theorem degree_le_card (G : SiteGraph V T) (u : V) :
    degree G u ≤ Fintype.card V := by
  unfold degree neighbors
  exact Finset.card_filter_le _ _

theorem siteType_eq_of_eq (G : SiteGraph V T) {u v : V} (h : u = v) :
    G.siteType u = G.siteType v := by
  simp [h]

end Lean4Chemistry.Foundations.Graphs
