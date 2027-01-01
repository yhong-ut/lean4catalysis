/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Evidence.Measurements

/-!
# Typed paper claims

Paper adapters need to preserve the distinction between a theorem proved in
Lean and a statement that a paper reports, fits, assumes, or leaves as a
hypothesis. `PaperClaim` stores that status together with the proposition and
its provenance. Only the `proved` constructor carries a proof of the claim.
-/

namespace Lean4Chemistry.Evidence.PaperClaims

open Lean4Chemistry.Evidence.Measurements

inductive ClaimStatus
  | proved
  | assumed
  | reported
  | fitted
  | hypothesis
  | outOfScope
  deriving DecidableEq, Repr

inductive ClaimEvidence (statement : Prop) : Type
  | proved (proof : statement)
  | assumed
  | reported
  | fitted
  | hypothesis
  | outOfScope

structure PaperReference where
  citationKey : String
  title : String
  authors : String
  venue : String
  year : Nat
  doi : Option String
  url : Option String

def ClaimEvidence.status {statement : Prop} : ClaimEvidence statement → ClaimStatus
  | .proved _ => .proved
  | .assumed => .assumed
  | .reported => .reported
  | .fitted => .fitted
  | .hypothesis => .hypothesis
  | .outOfScope => .outOfScope

def ClaimEvidence.proof? {statement : Prop} (evidence : ClaimEvidence statement) :
    Option (PLift statement) :=
  match evidence with
  | .proved proof => some ⟨proof⟩
  | .assumed | .reported | .fitted | .hypothesis | .outOfScope => none

structure PaperClaim where
  label : String
  statement : Prop
  evidence : ClaimEvidence statement
  sourceKind : EvidenceSourceKind
  source : String
  notes : String
  reference : Option PaperReference

def PaperClaim.status (claim : PaperClaim) : ClaimStatus :=
  claim.evidence.status

def PaperClaim.withReference (claim : PaperClaim) (reference : PaperReference) : PaperClaim :=
  { claim with reference := some reference }

abbrev ClaimSet := List PaperClaim

def ClaimSet.byStatus (claims : ClaimSet) (status : ClaimStatus) : ClaimSet :=
  claims.filter (fun claim => claim.status = status)

def ClaimSet.missingReferences (claims : ClaimSet) : ClaimSet :=
  claims.filter (fun claim => claim.reference = none)

theorem ClaimSet.mem_byStatus_iff (claims : ClaimSet) (status : ClaimStatus)
    (claim : PaperClaim) :
    claim ∈ claims.byStatus status ↔ claim ∈ claims ∧ claim.status = status := by
  simp [ClaimSet.byStatus]

theorem ClaimSet.mem_missingReferences_iff (claims : ClaimSet) (claim : PaperClaim) :
    claim ∈ claims.missingReferences ↔ claim ∈ claims ∧ claim.reference = none := by
  simp [ClaimSet.missingReferences]

theorem ClaimEvidence.proof?_proved (statement : Prop) (proof : statement) :
    (ClaimEvidence.proved proof : ClaimEvidence statement).proof? = some ⟨proof⟩ := by
  rfl

theorem ClaimEvidence.proof?_none {statement : Prop} (evidence : ClaimEvidence statement)
    (hstatus : evidence.status ≠ .proved) : evidence.proof? = none := by
  cases evidence with
  | proved proof => exact (hstatus rfl).elim
  | assumed => rfl
  | reported => rfl
  | fitted => rfl
  | hypothesis => rfl
  | outOfScope => rfl

end Lean4Chemistry.Evidence.PaperClaims
