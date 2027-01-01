/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Evidence.Measurements
import Mathlib.Tactic

/-!
# Uncertainty-aware comparisons

Paper conclusions often compare a prediction with an experimental interval.
These definitions record compatibility as interval overlap or as a
dimension-preserving tolerance relation.
-/

namespace Lean4Chemistry.Evidence.Uncertainty

open Lean4Chemistry.Evidence.Measurements
open Lean4Chemistry.Foundations.Units

def intervalsOverlap (I J : Interval d) : Prop :=
  I.lower.value ≤ J.upper.value ∧ J.lower.value ≤ I.upper.value

theorem intervalsOverlap_symm (I J : Interval d) :
    intervalsOverlap I J ↔ intervalsOverlap J I := by
  unfold intervalsOverlap
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩

theorem intervalsOverlap_refl (I : Interval d) :
    intervalsOverlap I I := by
  unfold intervalsOverlap
  exact ⟨I.ordered, I.ordered⟩

def compatible (observed predicted : EvidenceRecord d) : Prop :=
  intervalsOverlap observed.interval predicted.interval

theorem compatible_symm (observed predicted : EvidenceRecord d) :
    compatible observed predicted ↔ compatible predicted observed :=
  intervalsOverlap_symm _ _

theorem compatible_refl (r : EvidenceRecord d) :
    compatible r r :=
  intervalsOverlap_refl r.interval

def WithinTolerance (x y tolerance : Quantity d) : Prop :=
  0 ≤ tolerance.value ∧ |x.value - y.value| ≤ tolerance.value

theorem withinTolerance_refl (x : Quantity d) (tolerance : Quantity d)
    (ht : 0 ≤ tolerance.value) :
    WithinTolerance x x tolerance := by
  unfold WithinTolerance
  simp [ht]

theorem withinTolerance_symm (x y tolerance : Quantity d) :
    WithinTolerance x y tolerance ↔ WithinTolerance y x tolerance := by
  unfold WithinTolerance
  rw [abs_sub_comm]

theorem exactEvidence_compatible (x : Quantity d) (kind : EvidenceKind)
    (source description : String) :
    compatible (exactEvidence x kind source description)
      (exactEvidence x kind source description) := by
  exact compatible_refl _

end Lean4Chemistry.Evidence.Uncertainty

