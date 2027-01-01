/-
Copyright (c) 2026 yhong-ut. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yhong-ut
-/

import Lean4catalysis

set_option linter.style.header false
set_option linter.style.longLine false

/-!
# Axiom audit

The paper-facing sample theorems are checked here so their current kernel
assumptions remain visible in build output.
-/

#print axioms Lean4Catalysis.Catalysis.COOxidation.atomInvariant_conserved
#print axioms Lean4Catalysis.Catalysis.COOxidation.co_carbon_rate_invariant
#print axioms Lean4Catalysis.Catalysis.COOxidation.rate_mono_barrier_of_assumptions
#print axioms Lean4Catalysis.PhysicalChemistry.DetailedBalance.detailedBalance_stationary
#print axioms Lean4Catalysis.PhysicalChemistry.Microkinetics.ODESolution.invariant_hasDerivAt
#print axioms Lean4Catalysis.PhysicalChemistry.Microkinetics.ODESolution.invariant_constant_of_isConserved
