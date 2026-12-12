import Zeta23.RHReference.Perron.LiteralRampMellin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Ring

/-!
Coefficient-linear right-line inversion for an absolutely convergent real
Dirichlet sequence. The ramp and its Mellin inversion are those of
LiteralRampMellin. The majorant and interchange generalize the historical
LiteralPerronDirichlet computation from Λ to an arbitrary input sequence.
-/

set_option autoImplicit false

noncomputable section

open Complex MeasureTheory Set

open Zeta23.RHReference

namespace Zeta23.Step4Compression.Analytic.Perron

def perronRightLine (t : ℝ) : ℂ := ((2 : ℝ) : ℂ) + t * I

private theorem verticalTwo_re (t : ℝ) : (perronRightLine t).re = 2 := by
  simp [perronRightLine]

private theorem continuous_verticalTwo : Continuous perronRightLine :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

variable (a : ℕ → ℝ)

private def perronLineTwoTerm (x : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (fun n => (a n : ℂ)) (perronRightLine t) n *
    (perronRampTransform (perronRightLine t) * (x : ℂ) ^ perronRightLine t)

private theorem continuous_verticalTwoRamp :
    Continuous (fun t => perronRampTransform (perronRightLine t)) := by
  unfold perronRampTransform
  apply continuous_const.div
  · exact continuous_verticalTwo.mul (continuous_verticalTwo.sub continuous_const)
  · intro t
    apply mul_ne_zero
    · intro heq
      have hr := congrArg Complex.re heq
      rw [verticalTwo_re, Complex.zero_re] at hr
      norm_num at hr
    · intro heq
      have hr := congrArg Complex.re (sub_eq_zero.mp heq)
      rw [verticalTwo_re, Complex.one_re] at hr
      norm_num at hr

private theorem verticalTwo_cpow_ne_zero {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    a ^ perronRightLine t ≠ 0 := by
  exact fun h => ha ((Complex.cpow_eq_zero_iff _ _).mp h).1

private theorem perronLineTwoTerm_continuous {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Continuous (perronLineTwoTerm a x n) := by
  change Continuous (fun t : ℝ => perronLineTwoTerm a x n t)
  by_cases hn : n = 0
  · subst n
    simpa [perronLineTwoTerm] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    simp only [perronLineTwoTerm, LSeries.term_of_ne_zero hn]
    exact (continuous_const.div
      (continuous_verticalTwo.const_cpow (Or.inl hnC)) (verticalTwo_cpow_ne_zero hnC)).mul
      (continuous_verticalTwoRamp.mul (continuous_verticalTwo.const_cpow (Or.inl hxC)))

private def perronLineTwoMajorant (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (‖LSeries.term (fun n => (a n : ℂ)) 2 n‖ * x ^ 2) * (1 + t ^ 2)⁻¹

private theorem norm_perronLineTwoTerm_le {x : ℝ} (hx : 0 < x) (n : ℕ) (t : ℝ) :
    ‖perronLineTwoTerm a x n t‖ ≤
      (‖LSeries.term (fun n => (a n : ℂ)) 2 n‖ * x ^ 2) * (1 + t ^ 2)⁻¹ := by
  have hn : ‖LSeries.term (fun n => (a n : ℂ)) (perronRightLine t) n‖ =
     ‖LSeries.term (fun n => (a n : ℂ)) 2 n‖ := by
    simp only [LSeries.norm_term_eq, verticalTwo_re]
    norm_num
  have hxpow : ‖(x : ℂ) ^ perronRightLine t‖ = x ^ 2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, verticalTwo_re, Real.rpow_two]
  have hW : ‖perronRampTransform (perronRightLine t)‖ ≤ (1 + t ^ 2)⁻¹ := by
    simpa [perronRightLine] using norm_perronRampTransform_vertical_two t
  rw [perronLineTwoTerm, norm_mul, norm_mul, hn, hxpow]
  calc
    _ ≤ ‖LSeries.term (fun n => (a n : ℂ)) 2 n‖ *
        ((1 + t ^ 2)⁻¹ * x ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (sq_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

private theorem perronLineTwoMajorant_integrable (x : ℝ) (n : ℕ) :
    Integrable (perronLineTwoMajorant a x n) :=
  integrable_inv_one_add_sq.const_mul _

private theorem perronLineTwoTerm_integrable {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Integrable (perronLineTwoTerm a x n) :=
  (perronLineTwoMajorant_integrable a x n).mono' (perronLineTwoTerm_continuous a hx n).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_perronLineTwoTerm_le a hx n))

private theorem perronLineTwo_summable_integral_norm {x : ℝ} (hx : 0 < x)
    (hseries : LSeriesSummable (fun n => (a n : ℂ)) 2) :
    Summable (fun n : ℕ => ∫ t : ℝ, ‖perronLineTwoTerm a x n t‖) := by
  have hL := hseries.norm
  have hMajorant : Summable (fun n : ℕ => ∫ t : ℝ, perronLineTwoMajorant a x n t) := by
    simpa only [perronLineTwoMajorant, integral_const_mul] using
      (hL.mul_right (x ^ 2)).mul_right (∫ t : ℝ, (1 + t ^ 2)⁻¹)
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => integral_mono (perronLineTwoTerm_integrable a hx n).norm
      (perronLineTwoMajorant_integrable a x n) (norm_perronLineTwoTerm_le a hx n)) hMajorant

private theorem integral_tsum_perronLineTwo {x : ℝ} (hx : 0 < x)
    (hseries : LSeriesSummable (fun n => (a n : ℂ)) 2) :
    (∫ t : ℝ, ∑' n : ℕ, perronLineTwoTerm a x n t) =
      ∑' n : ℕ, ∫ t : ℝ, perronLineTwoTerm a x n t :=
  (integral_tsum_of_summable_integral_norm (perronLineTwoTerm_integrable a hx)
    (perronLineTwo_summable_integral_norm a hx hseries)).symm

private theorem perronLineTwoTerm_ratio (ha : a 0 = 0) {x : ℝ} (hx : 0 < x) (n : ℕ) (t : ℝ) :
    perronLineTwoTerm a x n t = (a n : ℂ) *
      (((↑((n : ℝ) / x) : ℂ) ^ (-perronRightLine t)) * perronRampTransform (perronRightLine t)) := by
  by_cases hn : n = 0
  · simp [hn, ha, perronLineTwoTerm]
  rw [perronLineTwoTerm, LSeries.term_of_ne_zero hn, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hx.le]
  simp only [Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv, inv_inv]
  ring

private theorem complex_normalization (z : ℂ) :
    (1 / (2 * Real.pi : ℝ)) • z = (1 / (2 * (Real.pi : ℂ))) * z := by
  simp [Complex.real_smul]

private theorem perronLineTwo_inverse_term (ha : a 0 = 0) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, perronLineTwoTerm a x n t) =
      (a n : ℂ) * perronRamp ((n : ℝ) / x) := by
  by_cases hn : n = 0
  · simp [hn, ha, perronLineTwoTerm]
  have hy : 0 < (n : ℝ) / x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hx
  rw [show (fun t => perronLineTwoTerm a x n t) = (fun t : ℝ =>
    (a n : ℂ) *
      (((↑((n : ℝ) / x) : ℂ) ^ (-perronRightLine t)) * perronRampTransform (perronRightLine t))) from
        funext (perronLineTwoTerm_ratio a ha hx n), integral_const_mul, ← mul_assoc, mul_comm _ (a n : ℂ),
        mul_assoc]
  congr 1
  simpa only [mellinInv, perronRightLine, smul_eq_mul, complex_normalization] using
    mellinInv_perronRampTransform hy

private theorem weightedRightLine_eq_tsum (x t : ℝ) :
    LSeries (fun n => (a n : ℂ)) (perronRightLine t) *
      (perronRampTransform (perronRightLine t) * (x : ℂ) ^ perronRightLine t) =
      ∑' n : ℕ, perronLineTwoTerm a x n t := by
  unfold LSeries
  rw [← tsum_mul_right]
  rfl

/-- Absolute integrability on the line Re s = 2 follows from the same
summable Dirichlet coefficients and the integrable kernel (1+t²)⁻¹. -/
theorem integrable_weighted_right_line
    (hseries : LSeriesSummable (fun n => (a n : ℂ)) 2) {x : ℝ} (hx : 0 < x) :
    Integrable fun t : ℝ => LSeries (fun n => (a n : ℂ)) (perronRightLine t) *
      (perronRampTransform (perronRightLine t) * (x : ℂ) ^ perronRightLine t) := by
  simp_rw [weightedRightLine_eq_tsum a]
  let b := fun n => ‖LSeries.term (fun n => (a n : ℂ)) 2 n‖ * x^2
  have hb : Summable b := hseries.norm.mul_right _
  have hb0 (n : ℕ) : 0 ≤ b n := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hmaj (n : ℕ) (t : ℝ) : ‖perronLineTwoTerm a x n t‖ ≤ b n * (1+t^2)⁻¹ :=
    norm_perronLineTwoTerm_le a hx n t
  have hcont := continuous_tsum (perronLineTwoTerm_continuous a hx) hb (fun n t =>
    (hmaj n t).trans (mul_le_of_le_one_right (hb0 n) (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]))))
  apply (integrable_inv_one_add_sq.const_mul (∑' n, b n)).mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  have hmajSum := hb.mul_right (1+t^2)⁻¹
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hmaj n t) hmajSum
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum (fun n => hmaj n t) hmajSum).trans_eq
    (tsum_mul_right (f := b)))

/-- The right vertical line reconstructs the smoothed finite sum exactly,
including a zero-weight endpoint at integral x. -/
theorem rightLine_eq_weighted_ramp (ha : a 0 = 0)
    (hseries : LSeriesSummable (fun n => (a n : ℂ)) 2) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ t : ℝ, LSeries (fun n => (a n : ℂ)) (perronRightLine t) *
        (perronRampTransform (perronRightLine t) * (x : ℂ) ^ perronRightLine t)) =
      ↑(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x / (n : ℝ) - 1)) := by
  simp_rw [weightedRightLine_eq_tsum a]
  rw [integral_tsum_perronLineTwo a hx hseries, ← tsum_mul_left,
    tsum_congr (perronLineTwo_inverse_term a ha hx)]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊), Complex.ofReal_sum]
  · apply Finset.sum_congr rfl
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnx : (n : ℝ) ≤ x :=
      (Nat.le_floor_iff hx.le).1 (Finset.mem_Icc.mp hn).2
    unfold perronRamp
    rw [inv_div, max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hnpos).2 (by simpa using hnx)))]
    simp
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0, ha]
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hnx : x < (n : ℝ) := by
      by_contra! h
      exact hn (Finset.mem_Icc.mpr ⟨hn1, (Nat.le_floor_iff hx.le).2 h⟩)
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    unfold perronRamp
    rw [inv_div, max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hnpos).2 (by simpa using hnx.le)))]
    simp

end Zeta23.Step4Compression.Analytic.Perron
