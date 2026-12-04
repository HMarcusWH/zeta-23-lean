import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Abstract finite-product calculation from M55CountBudget.lean in
PR333_M55_Universal_Labelled_End_Period_Evaluation_2026-12-03, ZIP SHA-256
`2633e1b1922d43f82ea1127fbe4219145cf9d6d2c4be52afedd6973748562101`.
The inputs are a support size and a class-count family with supplied caps. -/
open Finset
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The two chains contribute `m + 1` and `m` class-count factors. -/
theorem m55_finite_class_count_bound (m N n : ℕ) (classes : Bool → ℕ → ℕ)
    (G : ℝ) (hG : 0 ≤ G) (hN : (N : ℝ) ≤ G ^ n)
    (hclass : ∀ z j, j ≤ m → (classes z j : ℝ) ≤ G) :
    ((N * ∏ z : Bool, ∏ j ∈ range (m + (!z).toNat), classes z j : ℕ) : ℝ) ≤
      G ^ (n + 2 * m + 1) := by
  have chainBound z : (∏ j ∈ range (m + (!z).toNat), (classes z j : ℝ)) ≤
      G ^ (m + (!z).toNat) := by
    calc
      _ ≤ ∏ _j ∈ range (m + (!z).toNat), G := by
        apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        intro j hj
        apply hclass
        have hj' := Finset.mem_range.mp hj
        cases z <;> simp at hj' <;> omega
      _ = _ := by simp
  push_cast
  have falseBound := chainBound false
  have trueBound := chainBound true
  simp at falseBound trueBound
  calc
    _ = (N : ℝ) * (∏ j ∈ range (m + 1), (classes false j : ℝ)) *
        (∏ j ∈ range m, (classes true j : ℝ)) := by
      simp
      ring
    _ ≤ G ^ n * G ^ (m + 1) * G ^ m := by
      have falseProductNonneg : 0 ≤ ∏ j ∈ range (m + 1), (classes false j : ℝ) :=
        Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      have trueProductNonneg : 0 ≤ ∏ j ∈ range m, (classes true j : ℝ) :=
        Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      exact mul_le_mul (mul_le_mul hN falseBound falseProductNonneg (pow_nonneg hG _))
        trueBound trueProductNonneg (mul_nonneg (pow_nonneg hG _) (pow_nonneg hG _))
    _ = _ := by
      rw [← pow_add, ← pow_add]
      congr 1 <;> omega

end Zeta23Arithmetic.Research.Step4Compression.Continuation
