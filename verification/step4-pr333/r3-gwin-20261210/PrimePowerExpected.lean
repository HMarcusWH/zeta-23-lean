module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Independent literal expectations for the R3 GWIN progression prime-power bridge.
Authored from the mathematical contracts before the candidate proof was written.
No candidate module is imported; every arithmetic-progression sum is expanded.
These are propositions, not assumptions or theorem suppliers.
-/

public section

open Filter
open scoped BigOperators

namespace R3PrimePowerExpected

@[expose] def gap_eq : Prop :=
  ∀ (q : ℕ) (a : ZMod q) (x : ℝ),
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0) -
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if (n : ZMod q) = a ∧ Nat.Prime n then Real.log (n : ℝ) else 0) =
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if (n : ZMod q) = a ∧ ¬Nat.Prime n
      then ArithmeticFunction.vonMangoldt n else 0

@[expose] def bounds : Prop :=
  ∀ (q : ℕ) (a : ZMod q) {x : ℝ}, 1 ≤ x →
    (0 ≤
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if (n : ZMod q) = a ∧ Nat.Prime n then Real.log (n : ℝ) else 0)) ∧
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if (n : ZMod q) = a ∧ Nat.Prime n then Real.log (n : ℝ) else 0)
      ≤ 2 * Real.sqrt x * Real.log x)

@[expose] def vk_absorption : Prop :=
  ∀ {c : ℝ}, 0 < c → ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) (a : ZMod q),
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if (n : ZMod q) = a ∧ Nat.Prime n then Real.log (n : ℝ) else 0)|
      ≤ x * Real.exp
        (-c * ((Real.log x) ^ (3 / 5 : ℝ) /
          (Real.log (Real.log x)) ^ (1 / 5 : ℝ)))

end R3PrimePowerExpected
