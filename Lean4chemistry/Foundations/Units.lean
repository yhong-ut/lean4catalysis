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

theorem energy_dimension :
    massDim + lengthDim + lengthDim - timeDim - timeDim = energyDim := rfl

theorem pressure_dimension :
    energyDim - lengthDim - lengthDim = pressureDim := rfl

end Lean4Chemistry.Foundations.Units
