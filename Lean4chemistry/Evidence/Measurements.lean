/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Foundations.Units

/-!
# Evidence records and uncertainty intervals

Numerical values reported by a paper are inputs to a formal model. They are
kept separate from theorems and carry a dimension, provenance, evidence kind,
and an interval that records uncertainty.
-/

namespace Lean4Chemistry.Evidence.Measurements

open Lean4Chemistry.Foundations.Units

inductive EvidenceKind
  | experimental
  | computational
  | fitted
  | assumed
  | hypothesis
  deriving DecidableEq, Repr

inductive EvidenceSourceKind
  | paper
  | citation
  | theory
  | computation
  | derived
  | unknown
  deriving DecidableEq, Repr

def EvidenceSourceKind.isKnown : EvidenceSourceKind → Prop
  | .unknown => False
  | _ => True

structure Interval (d : Dimension) where
  lower : Quantity d
  upper : Quantity d
  ordered : lower.value ≤ upper.value

def Interval.contains (I : Interval d) (x : Quantity d) : Prop :=
  I.lower.value ≤ x.value ∧ x.value ≤ I.upper.value

theorem Interval.lower_contains (I : Interval d) :
    I.contains I.lower := by
  exact ⟨le_rfl, I.ordered⟩

theorem Interval.upper_contains (I : Interval d) :
    I.contains I.upper := by
  exact ⟨I.ordered, le_rfl⟩

structure EvidenceRecord (d : Dimension) where
  interval : Interval d
  kind : EvidenceKind
  sourceKind : EvidenceSourceKind
  source : String
  description : String

def EvidenceRecord.contains (r : EvidenceRecord d) (x : Quantity d) : Prop :=
  r.interval.contains x

def exactInterval (x : Quantity d) : Interval d :=
  { lower := x
    upper := x
    ordered := le_rfl }

def exactEvidenceWithSourceKind (x : Quantity d) (kind : EvidenceKind)
    (sourceKind : EvidenceSourceKind) (source description : String) : EvidenceRecord d :=
  { interval := exactInterval x
    kind := kind
    sourceKind := sourceKind
    source := source
    description := description }

def exactEvidence (x : Quantity d) (kind : EvidenceKind)
    (source description : String) : EvidenceRecord d :=
  exactEvidenceWithSourceKind x kind .unknown source description

theorem exactEvidenceWithSourceKind_contains (x : Quantity d) (kind : EvidenceKind)
    (sourceKind : EvidenceSourceKind) (source description : String) :
    (exactEvidenceWithSourceKind x kind sourceKind source description).contains x := by
  exact ⟨le_rfl, le_rfl⟩

theorem exactEvidence_contains (x : Quantity d) (kind : EvidenceKind)
    (source description : String) :
    (exactEvidence x kind source description).contains x := by
  exact ⟨le_rfl, le_rfl⟩

theorem evidence_contains_lower (r : EvidenceRecord d) :
    r.contains r.interval.lower :=
  r.interval.lower_contains

theorem evidence_contains_upper (r : EvidenceRecord d) :
    r.contains r.interval.upper :=
  r.interval.upper_contains

end Lean4Chemistry.Evidence.Measurements

