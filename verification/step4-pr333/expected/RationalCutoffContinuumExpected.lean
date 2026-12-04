import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Statement-only comparison for the continuum center in RH2 §3. -/

open scoped BigOperators

namespace Step4PR333Expected.RationalCutoffContinuum

def ContinuumExchange : Prop :=
  ∀ x y : ℝ, 0 < y → y ≤ x →
    (∫ t in y..x, ∑ j ∈ Finset.Icc 1 ⌊x / t⌋₊, (ArithmeticFunction.moebius j : ℝ)) =
      ∑ j ∈ Finset.Icc 1 ⌊x / y⌋₊, (ArithmeticFunction.moebius j : ℝ) * (x / (j : ℝ) - y)

end Step4PR333Expected.RationalCutoffContinuum
