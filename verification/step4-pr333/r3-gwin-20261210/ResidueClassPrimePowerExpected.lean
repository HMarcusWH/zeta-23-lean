module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.ZMod.Basic

/-! Independent literal expectations for the R3 GWIN residue-class prime-power
correction. Authored and frozen before the candidate proof. No project imports
or candidate definitions are used. These are propositions, not proof claims. -/

public section
noncomputable section
open Finset Real Filter

namespace R3GWINExpected

def correctionIdentity : Prop :=
  ∀ (q : ℕ) (a : ZMod q) (x : ℝ),
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0) -
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if n.Prime ∧ (n : ZMod q) = a then Real.log n else 0) =
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if ¬n.Prime ∧ (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0

def correctionNonnegative : Prop :=
  ∀ (q : ℕ) (a : ZMod q) (x : ℝ),
    0 ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0) -
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if n.Prime ∧ (n : ZMod q) = a then Real.log n else 0)

def correctionBound : Prop :=
  ∀ (q : ℕ) (a : ZMod q) {x : ℝ}, 1 ≤ x →
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0) -
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      if n.Prime ∧ (n : ZMod q) = a then Real.log n else 0) ≤
      2 * Real.sqrt x * Real.log x

def correctionAbsorption : Prop :=
  ∀ {c : ℝ}, 0 < c → ∀ᶠ x : ℝ in atTop,
    ∀ (q : ℕ) (a : ZMod q),
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if (n : ZMod q) = a then ArithmeticFunction.vonMangoldt n else 0) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if n.Prime ∧ (n : ZMod q) = a then Real.log n else 0)| ≤
        x * Real.exp (-c * ((Real.log x) ^ (3 / 5 : ℝ) /
          (Real.log (Real.log x)) ^ (1 / 5 : ℝ)))

end R3GWINExpected
