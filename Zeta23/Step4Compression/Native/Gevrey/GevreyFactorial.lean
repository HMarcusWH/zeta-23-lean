import Zeta23.Step4Compression.Native.Gevrey.GevreyStrip

noncomputable section

open Filter Finset
open scoped Topology
open Zeta23.CCM.UniversalSinc

namespace Step4.GevreyStrip

private def headCost (A : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((n+1).factorial : ℝ) / A ^ n

private theorem headCost_succ {A : ℝ} (hA : 0 < A) (n : ℕ) :
    headCost A (n+1) = headCost A n * (((n : ℝ) + 1) * ((n : ℝ) + 2) / A) := by
  simp only [headCost, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp [hA.ne']
  ring

private theorem norm_factor_le_cost {s : ℝ} (hs : 0 < s) (z : ℂ) (hr : z.re ≠ 0) (n : ℕ) :
    ‖sinc ((width s n : ℂ) * z)‖ ≤ Real.exp (width s n * |z.im|) *
      (((n : ℝ) + 1) * ((n : ℝ) + 2) / (s * |z.re|)) := by
  apply (norm_scaled_sinc_le_strip_min z (width_pos hs n) hr).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (min_le_right _ _).trans_eq
  rw [width]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1,h2,hs.ne', abs_ne_zero.mpr hr]

private theorem norm_prefix_le_headCost {s : ℝ} (hs : 0 < s) (z : ℂ) (hr : z.re ≠ 0)
    (N M : ℕ) : ‖∏ i ∈ range M, sinc ((width s i : ℂ) * z)‖ ≤
      Real.exp ((∑ i ∈ range M, width s i) * |z.im|) * headCost (s * |z.re|) (min M N) := by
  have hA := mul_pos hs (abs_pos.mpr hr)
  have hp (k : ℕ) : 0 ≤ headCost (s * |z.re|) k := by unfold headCost; positivity
  induction M with
  | zero => simp [headCost]
  | succ M ih =>
    rw [prod_range_succ, norm_mul, sum_range_succ, add_mul, Real.exp_add]
    by_cases hMN : M < N
    · rw [Nat.min_eq_left (by omega : M+1 ≤ N), headCost_succ hA]
      rw [Nat.min_eq_left hMN.le] at ih
      exact (mul_le_mul ih (norm_factor_le_cost hs z hr M) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (hp _))).trans_eq (by ring)
    · rw [Nat.min_eq_right (by omega : N ≤ M+1)]
      rw [Nat.min_eq_right (by omega : N ≤ M)] at ih
      exact (mul_le_mul ih (norm_scaled_sinc_le z (width_nonneg hs.le M)) (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (hp _))).trans_eq (by ring)

/-- Retain each individual inverse-width saving through any chosen head. -/
theorem norm_densityTransform_le_factorial (z : ℂ) {s : ℝ} (hs : 0 < s) (hr : z.re ≠ 0)
    (N : ℕ) : ‖Zeta23.paperFT (originalDensityComplex s) z‖ ≤ Real.exp (s * |z.im|) *
      ((N.factorial : ℝ) * ((N+1).factorial : ℝ) / (s * |z.re|) ^ N) := by
  rw [paperFT_originalDensityComplex hs]
  apply le_of_tendsto (tendsto_partial_product hs.le z).norm
  filter_upwards [eventually_ge_atTop N] with M hM
  have hp := norm_prefix_le_headCost hs z hr N M
  rw [Nat.min_eq_right hM, sum_width_range] at hp
  apply hp.trans
  apply mul_le_mul_of_nonneg_right _ (by unfold headCost; positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h : 0 ≤ s / ((M : ℝ) + 1) := by positivity
  linarith

#print axioms norm_densityTransform_le_factorial

end Step4.GevreyStrip
