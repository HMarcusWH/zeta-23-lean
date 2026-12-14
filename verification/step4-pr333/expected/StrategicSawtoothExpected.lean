import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open scoped BigOperators ArithmeticFunction
open Finset

namespace StrategicSawtoothExpected

def FactorialSawtooth : Prop :=
  ∀ {x : ℝ}, 0 ≤ x →
    (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * Int.fract (x / (n : ℝ))) =
      x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n : ℝ)) -
      Real.log ((Nat.floor x).factorial : ℝ)

def HighTailSawtooth : Prop :=
  ∀ (y : ℕ) {x : ℝ}, 0 ≤ x →
    (∑ n ∈ Ioc y ⌊x⌋₊, Λ n * Int.fract (x / (n : ℝ))) =
      x * (∑ n ∈ Ioc y ⌊x⌋₊, Λ n / (n : ℝ)) -
      (∑ j ∈ Ioc 0 ⌊x / (y + 1 : ℕ)⌋₊, ∑ n ∈ Ioc y ⌊x / (j : ℝ)⌋₊, Λ n)

end StrategicSawtoothExpected
