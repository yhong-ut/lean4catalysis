/-
Copyright (c) 2026 hongfamily. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hongfamily
-/

import Mathlib.Tactic

/-!
# Dimensional physical quantities

Paper-facing APIs should distinguish energy, length, time, and other
quantities at the type level.  This file provides a small dimension algebra
for that purpose.  Numerical unit conversions can be added on top of these
types without changing the chemistry models.
-/

namespace Lean4Chemistry.Foundations.Units

/-- Exponents of the base dimensions used by the first chemistry models. -/
structure Dimension where
  mass : Int
  length : Int
  time : Int
  amount : Int
  temperature : Int
  charge : Int
  deriving DecidableEq, Repr

instance : Add Dimension where
  add a b :=
    { mass := a.mass + b.mass
      length := a.length + b.length
      time := a.time + b.time
      amount := a.amount + b.amount
      temperature := a.temperature + b.temperature
      charge := a.charge + b.charge }

instance : Neg Dimension where
  neg a :=
    { mass := -a.mass
      length := -a.length
      time := -a.time
      amount := -a.amount
      temperature := -a.temperature
      charge := -a.charge }

instance : Sub Dimension where
  sub a b := a + -b

def dimensionless : Dimension :=
  { mass := 0, length := 0, time := 0, amount := 0, temperature := 0,
    charge := 0 }

def massDim : Dimension :=
  { mass := 1, length := 0, time := 0, amount := 0, temperature := 0,
    charge := 0 }

def lengthDim : Dimension :=
  { mass := 0, length := 1, time := 0, amount := 0, temperature := 0,
    charge := 0 }

def timeDim : Dimension :=
  { mass := 0, length := 0, time := 1, amount := 0, temperature := 0,
    charge := 0 }

def amountDim : Dimension :=
  { mass := 0, length := 0, time := 0, amount := 1, temperature := 0,
    charge := 0 }

def temperatureDim : Dimension :=
  { mass := 0, length := 0, time := 0, amount := 0, temperature := 1,
    charge := 0 }

def chargeDim : Dimension :=
  { mass := 0, length := 0, time := 0, amount := 0, temperature := 0,
    charge := 1 }

def energyDim : Dimension := massDim + lengthDim + lengthDim - timeDim - timeDim
def pressureDim : Dimension := energyDim - lengthDim - lengthDim
def rateDim (d : Dimension) : Dimension := d - timeDim
def frequencyDim : Dimension := -timeDim
def gasConstantDim : Dimension := energyDim - temperatureDim - amountDim

/-- A real-valued quantity carrying a dimension in its type. -/
structure Quantity (d : Dimension) where
  value : ℝ

/- A named scale for a dimension, relative to the canonical SI value. -/
structure Unit (d : Dimension) where
  symbol : String
  scale : ℝ
  scale_pos : 0 < scale

namespace Unit

/-- Interpret a numerical reading in this unit as a typed quantity. -/
def measure (u : Unit d) (x : ℝ) : Quantity d :=
  ⟨x * u.scale⟩

/-- Read a typed quantity in this unit. -/
noncomputable def read (u : Unit d) (q : Quantity d) : ℝ :=
  q.value / u.scale

/-- Convert a reading from one unit to another unit of the same dimension. -/
noncomputable def convert (source target : Unit d) (x : ℝ) : ℝ :=
  target.read (source.measure x)

theorem measure_value (u : Unit d) (x : ℝ) :
    (u.measure x).value = x * u.scale := rfl

theorem read_measure (u : Unit d) (x : ℝ) :
    u.read (u.measure x) = x := by
  unfold read measure
  field_simp [ne_of_gt u.scale_pos]

theorem convert_same (u : Unit d) (x : ℝ) :
    convert u u x = x := by
  exact read_measure u x

end Unit

namespace Quantity

instance : Zero (Quantity d) := ⟨⟨0⟩⟩
instance : Add (Quantity d) := ⟨fun x y => ⟨x.value + y.value⟩⟩
instance : Sub (Quantity d) := ⟨fun x y => ⟨x.value - y.value⟩⟩
instance : Neg (Quantity d) := ⟨fun x => ⟨-x.value⟩⟩

def ofReal (x : ℝ) : Quantity dimensionless := ⟨x⟩
def scale (a : ℝ) (x : Quantity d) : Quantity d := ⟨a * x.value⟩
def mul (x : Quantity d₁) (y : Quantity d₂) : Quantity (d₁ + d₂) :=
  ⟨x.value * y.value⟩
noncomputable def div (x : Quantity d₁) (y : Quantity d₂) : Quantity (d₁ - d₂) :=
  ⟨x.value / y.value⟩

theorem ofReal_value (x : ℝ) : (ofReal x).value = x := rfl
theorem add_value (x y : Quantity d) : (x + y).value = x.value + y.value := rfl
theorem sub_value (x y : Quantity d) : (x - y).value = x.value - y.value := rfl
theorem mul_value (x : Quantity d₁) (y : Quantity d₂) :
    (mul x y).value = x.value * y.value := rfl
theorem div_value (x : Quantity d₁) (y : Quantity d₂) :
    (div x y).value = x.value / y.value := rfl

end Quantity

abbrev Mass := Quantity massDim
abbrev Length := Quantity lengthDim
abbrev Time := Quantity timeDim
abbrev Amount := Quantity amountDim
abbrev Temperature := Quantity temperatureDim
abbrev Charge := Quantity chargeDim
abbrev Energy := Quantity energyDim
abbrev Pressure := Quantity pressureDim
abbrev Frequency := Quantity frequencyDim
abbrev GasConstant := Quantity gasConstantDim

/- Canonical SI units and one common submultiple for surface models. -/
def kilogram : Unit massDim :=
  { symbol := "kg", scale := 1, scale_pos := by norm_num }

def meter : Unit lengthDim :=
  { symbol := "m", scale := 1, scale_pos := by norm_num }

noncomputable def nanometer : Unit lengthDim :=
  { symbol := "nm", scale := (1 : ℝ) / 1_000_000_000, scale_pos := by norm_num }

def second : Unit timeDim :=
  { symbol := "s", scale := 1, scale_pos := by norm_num }

def mole : Unit amountDim :=
  { symbol := "mol", scale := 1, scale_pos := by norm_num }

def kelvin : Unit temperatureDim :=
  { symbol := "K", scale := 1, scale_pos := by norm_num }

def coulomb : Unit chargeDim :=
  { symbol := "C", scale := 1, scale_pos := by norm_num }

def joule : Unit energyDim :=
  { symbol := "J", scale := 1, scale_pos := by norm_num }

def pascal : Unit pressureDim :=
  { symbol := "Pa", scale := 1, scale_pos := by norm_num }

def hertz : Unit frequencyDim :=
  { symbol := "Hz", scale := 1, scale_pos := by norm_num }

def gasConstantSI : Unit gasConstantDim :=
  { symbol := "J/(mol K)", scale := 1, scale_pos := by norm_num }

theorem nanometer_to_meter (x : ℝ) :
    Unit.convert nanometer meter x = x / 1_000_000_000 := by
  unfold Unit.convert Unit.read Unit.measure nanometer meter
  norm_num
  ring

theorem energy_dimension :
    massDim + lengthDim + lengthDim - timeDim - timeDim = energyDim := rfl

theorem pressure_dimension :
    energyDim - lengthDim - lengthDim = pressureDim := rfl

end Lean4Chemistry.Foundations.Units
