/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Lean4chemistry.Evidence.Characterization
import Lean4chemistry.Foundations.Units

/-!
# Spectroscopy evidence

Spectra are stored as calibrated samples with a typed physical axis. Peak
windows and assignments remain evidence records, so a proposed species or
phase identification carries its confidence and basis instead of becoming an
unqualified equality.
-/

namespace Lean4Chemistry.Evidence.Spectroscopy

open Lean4Chemistry.Evidence.Characterization
open Lean4Chemistry.Evidence.Measurements
open Lean4Chemistry.Foundations.Units

def wavenumberDim : Dimension := -lengthDim

abbrev Wavenumber := Quantity wavenumberDim
abbrev SpectralFrequency := Frequency
abbrev PhotonEnergy := Energy
abbrev BindingEnergy := Energy
abbrev Signal := Quantity dimensionless

def reciprocalMeter : Unit wavenumberDim :=
  { symbol := "m^-1", scale := 1, scale_pos := by norm_num }

def relativeIntensity : Unit dimensionless :=
  { symbol := "a.u.", scale := 1, scale_pos := by norm_num }

inductive SpectralAxisKind
  | wavenumber
  | frequency
  | photonEnergy
  | bindingEnergy
  deriving DecidableEq, Repr

def SpectralAxisKind.dimension : SpectralAxisKind → Dimension
  | .wavenumber => wavenumberDim
  | .frequency => frequencyDim
  | .photonEnergy => energyDim
  | .bindingEnergy => energyDim

structure AxisCalibration (d : Dimension) where
  kind : SpectralAxisKind
  dimension_ok : kind.dimension = d
  unit : Unit d
  offset : ℝ
  step : ℝ
  step_ne_zero : step ≠ 0

def AxisCalibration.coordinate (calibration : AxisCalibration d)
    (channel : ℝ) : Quantity d :=
  calibration.unit.measure (calibration.offset + calibration.step * channel)

theorem AxisCalibration.coordinate_zero (calibration : AxisCalibration d) :
    calibration.coordinate 0 = calibration.unit.measure calibration.offset := by
  simp [AxisCalibration.coordinate]

structure SpectralSample (d : Dimension) where
  channel : ℝ
  signal : Signal

structure Spectrum (d : Dimension) where
  axis : AxisCalibration d
  signalUnit : Unit dimensionless
  samples : List (SpectralSample d)
  source : String
  processing : String

def Spectrum.sampleCoordinate (spectrum : Spectrum d)
    (sample : SpectralSample d) : Quantity d :=
  spectrum.axis.coordinate sample.channel

structure PeakAssignment (E S : Type) (d : Dimension) where
  window : Interval d
  target : CharacterizationTarget E S
  label : String
  confidence : CharacterizationConfidence
  basis : String

def PeakAssignment.sampleInWindow (assignment : PeakAssignment E S d)
    (spectrum : Spectrum d) (sample : SpectralSample d) : Prop :=
  assignment.window.contains (spectrum.sampleCoordinate sample)

def PeakAssignment.hasSample (assignment : PeakAssignment E S d)
    (spectrum : Spectrum d) : Prop :=
  ∃ sample ∈ spectrum.samples, assignment.sampleInWindow spectrum sample

theorem PeakAssignment.hasSample_of_mem
    (assignment : PeakAssignment E S d) (spectrum : Spectrum d)
    (sample : SpectralSample d) (hmem : sample ∈ spectrum.samples)
    (hin : assignment.sampleInWindow spectrum sample) :
    assignment.hasSample spectrum := by
  exact ⟨sample, hmem, hin⟩

structure SpectralRecord (E S : Type) (d : Dimension) where
  spectrum : Spectrum d
  characterization : CharacterizationRecord E S
  assignments : List (PeakAssignment E S d)
  spectroscopic : characterization.method.isSpectroscopic

def SpectralRecord.assignmentsHaveSamples
    (record : SpectralRecord E S d) : Prop :=
  ∀ assignment ∈ record.assignments, assignment.hasSample record.spectrum

theorem SpectralRecord.assignmentsHaveSamples_of_all
    (record : SpectralRecord E S d)
    (h : ∀ assignment ∈ record.assignments, assignment.hasSample record.spectrum) :
    record.assignmentsHaveSamples :=
  h

theorem SpectralRecord.method_is_spectroscopic
    (record : SpectralRecord E S d) :
    record.characterization.method.isSpectroscopic :=
  record.spectroscopic

end Lean4Chemistry.Evidence.Spectroscopy
