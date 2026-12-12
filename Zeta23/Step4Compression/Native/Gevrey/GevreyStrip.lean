import Zeta23.CCM.UniversalSincSourceComplexTransform
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Filter Finset
open scoped Topology
open Zeta23.CCM.UniversalSinc

namespace Step4.GevreyStrip

private theorem norm_exp_I_le (z : ℂ) :
    ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
  rw [Complex.norm_exp, Complex.mul_I_re]
  exact Real.exp_le_exp.mpr (neg_le_abs _)

private theorem norm_exp_neg_I_le (z : ℂ) :
    ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
  simpa only [Complex.neg_im, abs_neg] using norm_exp_I_le (-z)

theorem norm_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  exact (norm_sub_le _ _).trans (by linarith [norm_exp_I_le z, norm_exp_neg_I_le z])

theorem norm_cos_le_exp_abs_im (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  exact (norm_add_le _ _).trans (by linarith [norm_exp_I_le z, norm_exp_neg_I_le z])

theorem norm_sinc_le_exp_abs_im (z : ℂ) :
    ‖sinc z‖ ≤ Real.exp |z.im| := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sinc_of_ne_zero hz, norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => Complex.sin ((t : ℂ) * z))
    (f' := fun t : ℝ => Complex.cos ((t : ℂ) * z) * z)
    (C := Real.exp |z.im| * ‖z‖)
    (fun t _ => (by
      have hd := ((Complex.hasDerivAt_sin ((t : ℂ) * z)).comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).mul_const z)).comp_ofReal
      simpa [Function.comp_def] using hd.hasDerivWithinAt))
    (fun t ht => (by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
      apply (norm_cos_le_exp_abs_im _).trans
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le))
  simpa using hh

theorem norm_sinc_le_strip_min (z : ℂ) (hr : z.re ≠ 0) :
    ‖sinc z‖ ≤ Real.exp |z.im| * min 1 (1 / |z.re|) := by
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one]
  refine le_min (norm_sinc_le_exp_abs_im z) ?_
  have hz : z ≠ 0 := fun h => hr (by simp [h])
  rw [sinc_of_ne_zero hz, norm_div, mul_one_div]
  exact div_le_div₀ (Real.exp_pos _).le (norm_sin_le_exp_abs_im z)
    (abs_pos.mpr hr) (Complex.abs_re_le_norm _)

theorem norm_scaled_sinc_le (z : ℂ) {w : ℝ} (hw : 0 ≤ w) :
    ‖sinc ((w : ℂ) * z)‖ ≤ Real.exp (w * |z.im|) := by
  simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, abs_mul, abs_of_nonneg hw] using norm_sinc_le_exp_abs_im ((w : ℂ) * z)

theorem norm_scaled_sinc_le_strip_min (z : ℂ) {w : ℝ} (hw : 0 < w) (hr : z.re ≠ 0) :
    ‖sinc ((w : ℂ) * z)‖ ≤ Real.exp (w * |z.im|) * min 1 (1 / (w * |z.re|)) := by
  have hre : ((w : ℂ) * z).re ≠ 0 := by simpa using mul_ne_zero hw.ne' hr
  simpa only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, abs_mul, abs_of_pos hw] using
    norm_sinc_le_strip_min ((w : ℂ) * z) hre

private theorem norm_head (z : ℂ) {s : ℝ} (hs : 0 < s) {N n : ℕ} (hn : n < N)
    (hbudget : 2 * (N : ℝ) * ((N : ℝ) + 1) ≤ s * |z.re|) :
    ‖sinc ((width s n : ℂ) * z)‖ ≤ Real.exp (width s n * |z.im|) * (1 / 2) := by
  have h1 : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  have h2 : (n : ℝ) + 2 ≤ (N : ℝ) + 1 := by linarith
  have hdenpos : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  have hden := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg N)
  have hscaled : 2 ≤ width s n * |z.re| := by
    rw [width, div_mul_eq_mul_div]
    apply (le_div_iff₀ hdenpos).mpr
    nlinarith
  have hr : z.re ≠ 0 := by
    intro h
    norm_num [h] at hscaled
  apply (norm_scaled_sinc_le_strip_min z (width_pos hs n) hr).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (min_le_right _ _).trans (one_div_le_one_div_of_le (by norm_num) hscaled)

theorem norm_prefix_le (z : ℂ) {s : ℝ} (hs : 0 < s) (N M : ℕ)
    (hbudget : 2 * (N : ℝ) * ((N : ℝ) + 1) ≤ s * |z.re|) :
    ‖∏ n ∈ range M, sinc ((width s n : ℂ) * z)‖ ≤
      Real.exp ((∑ n ∈ range M, width s n) * |z.im|) * (1 / 2 : ℝ) ^ min M N := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ, norm_mul, sum_range_succ, add_mul, Real.exp_add]
    by_cases hMN : M < N
    · rw [Nat.min_eq_left (by omega : M + 1 ≤ N), pow_succ]
      rw [Nat.min_eq_left hMN.le] at ih
      exact (mul_le_mul ih (norm_head z hs hMN hbudget) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
    · rw [Nat.min_eq_right (by omega : N ≤ M + 1)]
      rw [Nat.min_eq_right (by omega : N ≤ M)] at ih
      exact (mul_le_mul ih (norm_scaled_sinc_le z (width_nonneg hs.le M))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem norm_product_le_strip_half_pow (z : ℂ) {s : ℝ} (hs : 0 < s) (N : ℕ)
    (hbudget : 2 * (N : ℝ) * ((N : ℝ) + 1) ≤ s * |z.re|) :
    ‖product s z‖ ≤ Real.exp (s * |z.im|) * (1 / 2 : ℝ) ^ N := by
  apply le_of_tendsto (tendsto_partial_product hs.le z).norm
  filter_upwards [eventually_ge_atTop N] with M hM
  have hp := norm_prefix_le z hs N M hbudget
  rw [Nat.min_eq_right hM, sum_width_range] at hp
  apply hp.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h : 0 ≤ s / ((M : ℝ) + 1) := by positivity
  linarith

/-- Choose the largest integral head licensed by the quadratic width budget. -/
theorem norm_product_le_gevrey (z : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖product s z‖ ≤ Real.exp (s * |z.im| +
      Real.log 2 * (3 - Real.sqrt (1 + 2 * (s * |z.re|))) / 2) := by
  let R := s * |z.re|
  have hR : 0 ≤ R := mul_nonneg hs.le (abs_nonneg _)
  have hrad : 0 ≤ 1 + 2 * R := by linarith
  have hroot := Real.sq_sqrt hrad
  have hroot_nonneg := Real.sqrt_nonneg (1 + 2 * R)
  have hroot_one : 1 ≤ Real.sqrt (1 + 2 * R) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 2 * R)
  let N : ℕ := ⌊(Real.sqrt (1 + 2 * R) - 1) / 2⌋₊
  have hN : (N : ℝ) ≤ (Real.sqrt (1 + 2 * R) - 1) / 2 := Nat.floor_le (by linarith)
  have hfloor : (Real.sqrt (1 + 2 * R) - 1) / 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hu : 2 * (N : ℝ) + 1 ≤ Real.sqrt (1 + 2 * R) := by linarith
  have hsquare := mul_le_mul hu hu (by positivity : 0 ≤ 2 * (N : ℝ) + 1) hroot_nonneg
  have hbudget : 2 * (N : ℝ) * ((N : ℝ) + 1) ≤ R := by nlinarith
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have harg : -(Real.log 2) * (N : ℝ) ≤ Real.log 2 * (3 - Real.sqrt (1 + 2 * R)) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hfloor.le hlog]
  have hexp : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hpow : (1 / 2 : ℝ) ^ N = Real.exp (-(Real.log 2) * (N : ℝ)) := by
    rw [← hexp, ← Real.exp_nat_mul, mul_comm]
  apply (norm_product_le_strip_half_pow z hs N hbudget).trans
  rw [hpow, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (add_le_add_right harg _)

theorem norm_densityTransform_le_gevrey (z : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖Zeta23.paperFT (originalDensityComplex s) z‖ ≤ Real.exp (s * |z.im| +
      Real.log 2 * (3 - Real.sqrt (1 + 2 * (s * |z.re|))) / 2) := by
  rw [paperFT_originalDensityComplex hs]
  exact norm_product_le_gevrey z hs

#print axioms norm_sinc_le_strip_min
#print axioms norm_scaled_sinc_le_strip_min
#print axioms norm_prefix_le
#print axioms norm_product_le_strip_half_pow
#print axioms norm_product_le_gevrey
#print axioms norm_densityTransform_le_gevrey

end Step4.GevreyStrip
