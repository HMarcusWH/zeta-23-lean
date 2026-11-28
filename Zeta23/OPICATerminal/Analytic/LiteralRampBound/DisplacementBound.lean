import Zeta23.OPICATerminal.Analytic.LiteralRampBound.AbelNormalization
import Zeta23.OPICATerminal.Analytic.LiteralRampBound.ExplicitFormula

/-! The literal ramp envelope uses the actual zero displacement, the two
explicit-formula error bounds, and the pole-normalized Abel centering. -/

noncomputable section

namespace Zeta23.OPICATerminal.LiteralRampBound

open Filter
open Zeta23.OPICARound6.PrimeDeficit
open scoped Topology

private theorem normalized_ramp_tendsto_center :
    Tendsto (fun x : ℝ => literalG x / x) atTop
      (𝓝 (1 + Real.eulerMascheroniConstant + (archTestLimit - zeroTestLimit).re)) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    by simpa only [Real.rpow_one] using
      (Real.isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have hef : Tendsto (fun x : ℝ => (archTestIntegral x - zeroTestSum x).re)
      atTop (𝓝 ((archTestLimit - zeroTestLimit).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (archTestIntegral_tendsto_limit.sub zeroTestSum_tendsto_limit)
  have hc : Tendsto (fun _ : ℝ => 1 + Real.eulerMascheroniConstant) atTop
      (𝓝 (1 + Real.eulerMascheroniConstant)) := tendsto_const_nhds
  have h := (hc.sub hlog).add hef
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact (literalG_div_eq_exponentialEF hx).symm

/-- The constant term of the explicit formula is fixed by the principal Abel limit. -/
theorem literalRamp_exact_center_cancel :
    1 + Real.eulerMascheroniConstant + (archTestLimit - zeroTestLimit).re = 0 :=
  literalRamp_normalized_limit_eq_zero normalized_ramp_tendsto_center

theorem literalRamp_normalized_limit_zero :
    Tendsto (fun x : ℝ => literalG x / x) atTop (𝓝 0) := by
  simpa only [literalRamp_exact_center_cancel] using normalized_ramp_tendsto_center

/-- A uniform envelope for the native literal ramp at the actual displacement.
The constant is fixed for all x ≥ 2, including at endpoint displacement. -/
theorem literal_ramp_abs_le_displacement :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
      |literalG x| ≤ K * x ^ (1 / 2 + displacement) := by
  have hz : 0 ≤ zeroRampWeightSum := tsum_nonneg fun ρ =>
    div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have ha : 0 ≤ muQuadraticMass := MeasureTheory.integral_nonneg fun r =>
    div_nonneg (abs_nonneg _) (by positivity)
  refine ⟨2 + (3 / 2) * (zeroRampWeightSum + muQuadraticMass), by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 2 by norm_num)
  have hmon : x ^ (-(1 / 2 : ℝ)) ≤ x ^ (displacement - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [displacement_nonneg])
  have hnormal := literalG_div_eq_exponentialEF hx
  have hcent := literalRamp_exact_center_cancel
  have heq : literalG x / x =
      -(Real.log x / x) +
        ((archTestIntegral x - archTestLimit) - (zeroTestSum x - zeroTestLimit)).re := by
    simp only [Complex.sub_re] at hnormal hcent ⊢
    linarith
  have hp : x ^ (1 / 2 : ℝ) = x * x ^ (-(1 / 2 : ℝ)) := by
    rw [show (1 / 2 : ℝ) = 1 + -(1 / 2) by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have hp' : x * x ^ (displacement - 1 / 2) = x ^ (1 / 2 + displacement) := by
    rw [show (1 / 2 + displacement : ℝ) = 1 + (displacement - 1 / 2) by ring,
      Real.rpow_add hx0, Real.rpow_one]
  have hft : |((archTestIntegral x - archTestLimit) - (zeroTestSum x - zeroTestLimit)).re| ≤
      ((3 / 2) * (zeroRampWeightSum + muQuadraticMass)) * x ^ (displacement - 1 / 2) := by
    calc
      _ ≤ ‖(archTestIntegral x - archTestLimit) - (zeroTestSum x - zeroTestLimit)‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖archTestIntegral x - archTestLimit‖ + ‖zeroTestSum x - zeroTestLimit‖ :=
        norm_sub_le _ _
      _ ≤ (3 / 2) * muQuadraticMass * x ^ (-(1 / 2 : ℝ)) +
          (3 / 2) * zeroRampWeightSum * x ^ (displacement - 1 / 2) :=
        add_le_add (archTestIntegral_sub_limit_le hx) (zeroTestSum_sub_limit_le hx)
      _ ≤ (3 / 2) * muQuadraticMass * x ^ (displacement - 1 / 2) +
          (3 / 2) * zeroRampWeightSum * x ^ (displacement - 1 / 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hmon (by positivity)) _
      _ = _ := by ring
  calc
    |literalG x| = x * |literalG x / x| := by
      rw [abs_div, abs_of_pos hx0]
      field_simp [hx0.ne'] <;> ring
    _ ≤ x * (Real.log x / x +
        ((3 / 2) * (zeroRampWeightSum + muQuadraticMass)) * x ^ (displacement - 1 / 2)) := by
      rw [heq]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hx0.le
      rw [abs_neg, abs_of_nonneg (div_nonneg hlog0 hx0.le)]
      exact add_le_add_left hft _
    _ = Real.log x +
        ((3 / 2) * (zeroRampWeightSum + muQuadraticMass)) *
          (x * x ^ (displacement - 1 / 2)) := by field_simp [hx0.ne'] <;> ring
    _ ≤ 2 * (x * x ^ (displacement - 1 / 2)) +
        ((3 / 2) * (zeroRampWeightSum + muQuadraticMass)) *
          (x * x ^ (displacement - 1 / 2)) := by
      refine add_le_add_right ?_ _
      calc
        Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by linarith
        _ ≤ 2 * (x * x ^ (displacement - 1 / 2)) := by
          rw [hp]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmon hx0.le) (by norm_num)
    _ = _ := by rw [hp'] <;> ring

end Zeta23.OPICATerminal.LiteralRampBound

