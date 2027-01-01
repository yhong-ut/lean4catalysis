/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Evidence.Measurements

/-!
# Computational and fitted evidence

Computational results and fitted parameters are inputs to a paper adapter.
These records retain the dimensional interval from `Measurements` and add the
provenance needed to distinguish a simulation output or a fit from a theorem.
-/

namespace Lean4Chemistry.Evidence.ComputationalEvidence

open Lean4Chemistry.Evidence.Measurements
open Lean4Chemistry.Foundations.Units

inductive ComputationalMethod
  | dft
  | molecularDynamics
  | kineticMonteCarlo
  | other (name : String)
  deriving DecidableEq, Repr

structure ComputationalProvenance where
  method : ComputationalMethod
  software : String
  version : String
  settings : String
  source : String
  inputDescription : String
  notes : String

structure ComputationalRecord (d : Dimension) where
  evidence : EvidenceRecord d
  provenance : ComputationalProvenance
  kind_is_computational : evidence.kind = .computational

def ComputationalRecord.contains (record : ComputationalRecord d)
    (x : Quantity d) : Prop :=
  record.evidence.contains x

def computationalRecord (interval : Interval d) (source description : String)
    (provenance : ComputationalProvenance) : ComputationalRecord d :=
  { evidence :=
      { interval := interval
        kind := .computational
        sourceKind := .computation
        source := source
        description := description }
    provenance := provenance
    kind_is_computational := rfl }

structure FittedParameter (d : Dimension) where
  evidence : EvidenceRecord d
  model : String
  objective : String
  dataset : String
  fitMethod : String
  software : String
  version : String
  notes : String
  kind_is_fitted : evidence.kind = .fitted

def FittedParameter.contains (parameter : FittedParameter d)
    (x : Quantity d) : Prop :=
  parameter.evidence.contains x

def fittedParameter (interval : Interval d) (source description : String)
    (model objective dataset fitMethod software version notes : String) :
    FittedParameter d :=
  { evidence :=
      { interval := interval
        kind := .fitted
        sourceKind := .derived
        source := source
        description := description }
    model := model
    objective := objective
    dataset := dataset
    fitMethod := fitMethod
    software := software
    version := version
    notes := notes
    kind_is_fitted := rfl }

theorem computationalRecord_contains_lower (record : ComputationalRecord d) :
    record.contains record.evidence.interval.lower :=
  evidence_contains_lower record.evidence

theorem fittedParameter_contains_upper (parameter : FittedParameter d) :
    parameter.contains parameter.evidence.interval.upper :=
  evidence_contains_upper parameter.evidence

end Lean4Chemistry.Evidence.ComputationalEvidence
