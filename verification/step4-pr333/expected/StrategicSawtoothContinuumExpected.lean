import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Finset
open scoped BigOperators

namespace StrategicSawtoothContinuumExpected

def FloorIntegral : Prop :=
  ∀ {y x : ℝ}, 0 < y → y ≤ x →
    (∫ u in y..x, (⌊x / u⌋₊ : ℝ)) =
      ∑ j ∈ Ioc 0 ⌊x / y⌋₊, (x / (j : ℝ) - y)

def HarmonicIntegral : Prop :=
  ∀ {x : ℝ}, 1 ≤ x →
    (∫ u in (1 : ℝ)..x, (⌊x / u⌋₊ : ℝ)) =
      x * (∑ j ∈ Ioc 0 ⌊x⌋₊, (j : ℝ)⁻¹) - (⌊x⌋₊ : ℝ)

end StrategicSawtoothContinuumExpected
