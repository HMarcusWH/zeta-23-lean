import Zeta23.Step4Compression.Native.S5Prefix.Targets

/-! Independent comparison statements for the supplemental cofactor budget.
Authored from the frozen finite-sum definitions, without importing the candidate.
The energy, normalized prefix, global maximum and Mertens hypothesis are expanded.
This is additional, UNCOMPILED review evidence; it does not replace a frozen fixture.
-/

noncomputable section
open Real Set
open scoped BigOperators
open Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Native.S5Prefix

namespace S5PCofactorBudgetExpected

def finiteCofactorBudget : Prop :=
  ∀ α X : ℝ,
    (∑ k ∈ Finset.Icc 2 (cofactorCutoff α X),
      (prefixMax α X k / Real.sqrt (lowerCutoff α X k))^2) ≤
    ((Finset.Icc 2 (cofactorCutoff α X)).card : ℝ) *
      (sSup (insert 0 {z : ℝ | ∃ k : ℕ, 2 ≤ k ∧
        k ≤ cofactorCutoff α X ∧
        z = prefixMax α X k / Real.sqrt (lowerCutoff α X k)}))^2

def mertensCofactorBudget : Prop :=
  ∀ α X B : ℝ, admissibleX X → 0 ≤ B →
    (∀ n : ℕ, (n : ℝ) ≤ X →
      |∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.moebius m : ℝ)| ≤
        B * Real.sqrt n) →
    (∑ k ∈ Finset.Icc 2 (cofactorCutoff α X),
      (prefixMax α X k / Real.sqrt (lowerCutoff α X k))^2) ≤
      ((Finset.Icc 2 (cofactorCutoff α X)).card : ℝ) *
        (2 * B * Real.log X)^2

def emptyCofactorBudget : Prop :=
  ∀ α X : ℝ, cofactorCutoff α X ≤ 1 →
    (∑ k ∈ Finset.Icc 2 (cofactorCutoff α X),
      (prefixMax α X k / Real.sqrt (lowerCutoff α X k))^2) = 0

end S5PCofactorBudgetExpected
