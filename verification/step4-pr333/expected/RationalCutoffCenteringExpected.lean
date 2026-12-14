import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Statement-only comparison surface for §3 of Rational Prime Height Comparison.
These types use only the pinned Mathlib Möbius function, signed floor differences,
and the real logarithm. -/

open scoped BigOperators

namespace Step4PR333Expected.RationalCutoffCentering

def DivisorExchange : Prop :=
  ∀ x y : ℝ, 0 < y → y ≤ x →
    (∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊x / (k : ℝ)⌋₊, (ArithmeticFunction.moebius n : ℝ)) =
    ∑ n ∈ Finset.Icc 1 ⌊x / y⌋₊, (ArithmeticFunction.moebius n : ℝ) *
      ((⌊x / (n : ℝ)⌋ : ℝ) - (⌊y⌋ : ℝ))

def FloorPayment : Prop :=
  ∀ x y : ℝ,
    let cofactors := Finset.Icc 1 ⌊x / y⌋₊
    let discrete := ∑ n ∈ cofactors, (ArithmeticFunction.moebius n : ℝ) *
      ((⌊x / (n : ℝ)⌋ : ℝ) - (⌊y⌋ : ℝ))
    let continuous := ∑ n ∈ cofactors,
      (ArithmeticFunction.moebius n : ℝ) * (x / (n : ℝ) - y)
    |discrete - continuous| ≤ (⌊x / y⌋₊ : ℝ)

def LogPayment : Prop :=
  ∀ x y L q : ℝ,
    let cofactors := Finset.Icc 1 ⌊x / y⌋₊
    let discrete := ∑ n ∈ cofactors, (ArithmeticFunction.moebius n : ℝ) *
      ((⌊x / (n : ℝ)⌋ : ℝ) - (⌊y⌋ : ℝ))
    let continuous := ∑ n ∈ cofactors,
      (ArithmeticFunction.moebius n : ℝ) * (x / (n : ℝ) - y)
    |L - discrete * Real.log q - (L - continuous)| ≤
      (⌊x / y⌋₊ : ℝ) + |discrete| * |Real.log q - 1|

end Step4PR333Expected.RationalCutoffCentering
