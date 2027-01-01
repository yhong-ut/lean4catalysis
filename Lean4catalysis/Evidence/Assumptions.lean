/-
Copyright (c) 2026 yhong-ut. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: yhong-ut
-/

import Lean4catalysis.Evidence.Measurements

/-!
# Formal assumption ledgers

Paper adapters often use several assumptions that are independent of the
theorems proved from them. An entry keeps the formal proposition, its role,
and its provenance together. A ledger can then be passed to a theorem as one
explicit satisfaction hypothesis.
-/

namespace Lean4Catalysis.Evidence.Assumptions

open Lean4Catalysis.Evidence.Measurements

inductive AssumptionKind
  | physical
  | modeling
  | domain
  | kinetic
  | thermodynamic
  deriving DecidableEq, Repr

structure AssumptionEntry where
  label : String
  statement : Prop
  kind : AssumptionKind
  sourceKind : EvidenceSourceKind
  source : String
  description : String

abbrev AssumptionLedger := List AssumptionEntry

namespace AssumptionLedger

/-- Every formal proposition recorded in a ledger holds. -/
def Satisfies (ledger : AssumptionLedger) : Prop :=
  ∀ entry, entry ∈ ledger → entry.statement

def sourcesRecorded (ledger : AssumptionLedger) : Prop :=
  ∀ entry ∈ ledger, entry.source ≠ "" ∧ entry.sourceKind.isKnown

theorem satisfies_nil : Satisfies [] := by
  intro entry hmem
  simp at hmem

theorem satisfies_cons_iff (entry : AssumptionEntry) (ledger : AssumptionLedger) :
    Satisfies (entry :: ledger) ↔ entry.statement ∧ Satisfies ledger := by
  constructor
  · intro h
    refine ⟨h entry (by simp), ?_⟩
    intro entry' hmem
    exact h entry' (by simp [hmem])
  · rintro ⟨hentry, hledger⟩ entry' hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hentry
    · exact hledger entry' hmem

theorem statement_of_mem {ledger : AssumptionLedger} (h : Satisfies ledger)
    {entry : AssumptionEntry} (hmem : entry ∈ ledger) : entry.statement :=
  h entry hmem

theorem satisfies_append_iff (left right : AssumptionLedger) :
    Satisfies (left ++ right) ↔ Satisfies left ∧ Satisfies right := by
  constructor
  · intro h
    constructor
    · intro entry hmem
      exact h entry (List.mem_append_left _ hmem)
    · intro entry hmem
      exact h entry (List.mem_append_right _ hmem)
  · rintro ⟨hleft, hright⟩ entry hmem
    simp only [List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact hleft entry hmem
    · exact hright entry hmem

end AssumptionLedger

end Lean4Catalysis.Evidence.Assumptions
