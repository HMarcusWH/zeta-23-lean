import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-! The root-witness proof from ST28, §3. The local field maps may vary with
the index; a single complex root of the original witness is used throughout. -/

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

open Filter
open scoped BigOperators

private theorem norm_le_exp_div_of_pow {F : Type*} [NormedField F] {k : ℕ}
    (hk : 0 < k) {x y : F} {a : ℝ} (hxy : x ^ k = y) (hy : ‖y‖ ≤ Real.exp a) :
    ‖x‖ ≤ Real.exp (a / k) := by
  apply le_of_pow_le_pow_left₀ hk.ne' (Real.exp_nonneg _)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← norm_pow, hxy, ← Real.exp_nat_mul, mul_div_cancel₀ _ hkR.ne']
  exact hy

/-- A positive power equality divides the height witness budget, including a
signed budget. The same complex root works in all archimedean and local maps. -/
theorem st28_height_witness_root {I : Type*} (K : I → Type*) [∀ i, NormedField (K i)]
    (p : I → ℕ) (f : ∀ i, ℂ →+* K i) (X Y : I → ℂ) (k : ℕ) (C : ℝ)
    (hk : 0 < k) (hXY : ∀ i, X i ^ k = Y i)
    (h : ∃ (H : ℂ) (α : ℝ) (e : ℕ → ℝ), H ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ Real.exp α) ∧
      (∀ i, ‖f i (H * Y i)‖ ≤ Real.exp (e (p i))) ∧
      ∀ᶠ M : ℕ in atTop, α + ∑ l ∈ Finset.range M with l.Prime, e l ≤ C) :
    ∃ (R : ℂ) (β : ℝ) (a : ℕ → ℝ), R ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ R‖ ≤ Real.exp β) ∧
      (∀ i, ‖f i (R * X i)‖ ≤ Real.exp (a (p i))) ∧
      ∀ᶠ M : ℕ in atTop, β + ∑ l ∈ Finset.range M with l.Prime, a l ≤ C / k := by
  obtain ⟨H, α, e, hH, hArch, hLocal, hBudget⟩ := h
  obtain ⟨R, hRoot⟩ := IsAlgClosed.exists_pow_nat_eq H hk
  have hR : R ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hk.ne'] at hRoot
    exact hH hRoot.symm
  refine ⟨R, α / k, fun p ↦ e p / k, hR, ?_, ?_, ?_⟩
  · intro σ
    exact norm_le_exp_div_of_pow hk (by rw [← map_pow, hRoot]) (hArch σ)
  · intro i
    exact norm_le_exp_div_of_pow hk
      (by rw [← map_pow, mul_pow, hRoot, hXY i]) (hLocal i)
  · have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    filter_upwards [hBudget] with M hM
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right hM (inv_nonneg.mpr hkR.le)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
