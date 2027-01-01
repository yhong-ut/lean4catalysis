/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Foundations.ChemistryTypes
import Lean4chemistry.Evidence.Measurements

/-!
# Characterization evidence

Characterization observations support a mechanism without becoming theorems
by default. Records keep the experimental method, target, provenance,
processing notes, and interpretation status explicit.
-/

namespace Lean4Chemistry.Evidence.Characterization

open Lean4Chemistry.Evidence.Measurements
open Lean4Chemistry.Foundations.ChemistryTypes

inductive CharacterizationMethod
  | microscopy
  | diffraction
  | surfaceAnalysis
  | thermalDesorption
  | thermalReduction
  | xps
  | xas
  | ir
  | raman
  | drifts
  | other (name : String)
  deriving DecidableEq, Repr

def CharacterizationMethod.isSpectroscopic : CharacterizationMethod → Prop
  | .xps | .xas | .ir | .raman | .drifts => True
  | _ => False

inductive InterpretationStatus
  | observation
  | assignment
  | assumption
  | hypothesis
  deriving DecidableEq, Repr

inductive CharacterizationConfidence
  | high
  | medium
  | low
  | unreported
  deriving DecidableEq, Repr

inductive CharacterizationTarget (E S : Type)
  | phase (phase : Phase)
  | species (species : PhaseSpecies E)
  | site (site : S)
  | speciesAtSite (species : PhaseSpecies E) (site : S)

structure CharacterizationRecord (E S : Type) where
  method : CharacterizationMethod
  target : CharacterizationTarget E S
  kind : EvidenceKind
  sourceKind : EvidenceSourceKind
  status : InterpretationStatus
  confidence : CharacterizationConfidence
  observation : String
  source : String
  processing : String

theorem CharacterizationMethod.xps_isSpectroscopic :
    CharacterizationMethod.xps.isSpectroscopic := by
  trivial

theorem CharacterizationMethod.xas_isSpectroscopic :
    CharacterizationMethod.xas.isSpectroscopic := by
  trivial

theorem CharacterizationMethod.ir_isSpectroscopic :
    CharacterizationMethod.ir.isSpectroscopic := by
  trivial

theorem CharacterizationMethod.raman_isSpectroscopic :
    CharacterizationMethod.raman.isSpectroscopic := by
  trivial

theorem CharacterizationMethod.drifts_isSpectroscopic :
    CharacterizationMethod.drifts.isSpectroscopic := by
  trivial

end Lean4Chemistry.Evidence.Characterization
