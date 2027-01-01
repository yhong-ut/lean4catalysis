/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Catalysis.PathwayEnergy
import Mathlib.Tactic

/-!
# Small reaction-pathway case study

This example records a three-site surface profile.  The middle site is a
shallow intermediate, while the final site is lower in energy.  The formal
barrier is therefore the uphill climb to the intermediate.
-/

namespace Lean4Chemistry.Catalysis.CaseStudies

open Lean4Chemistry.Catalysis.Barriers

/-- Energies of three consecutive sites in energy units. -/
def threeSiteEnergy : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

theorem threeSite_path_barrier :
    pathBarrier threeSiteEnergy
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] = 2 := by
  simp only [pathBarrier, stepBarrier, threeSiteEnergy, sub_zero]
  norm_num [max_eq_left, max_eq_right]

theorem threeSite_path_feasible :
    FeasiblePath threeSiteEnergy 2
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by
  repeat' apply And.intro
  all_goals simp only [FeasiblePath, stepBarrier, threeSiteEnergy, sub_zero]
  all_goals norm_num

end Lean4Chemistry.Catalysis.CaseStudies
