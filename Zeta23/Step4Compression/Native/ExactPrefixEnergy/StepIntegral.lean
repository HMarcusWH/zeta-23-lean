import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ContinuousMean
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Complete energy and its exact integral

Natural index `n` means physical cell `k = n + 1`. All sums below are complete
infinite sums. Integrability and absolute summability are proved before taking
their values. The cell identity is applied to the unchanged real-floor residual.
-/

noncomputable section

open Finset MeasureTheory Filter
open scoped BigOperators Topology

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

@[fun_prop]
theorem measurable_residual (J : ℕ) (o e : ℝ) : Measurable (residual J o e) := by
  unfold residual
  fun_prop

def residualBound (J : ℕ) (o e : ℝ) : ℝ :=
  1 + ∑ d ∈ sourceSupport J, |repairedWeight J o e d|

theorem residualBound_pos (J : ℕ) (o e : ℝ) : 0 < residualBound J o e := by
  unfold residualBound
  positivity

theorem residual_abs_le_bound (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (x : ℝ) :
    |residual J o e x| ≤ residualBound J o e :=
  residual_abs_le J o e hJ heven x

/-- Complete energy; the denominator is that of the physical cell `n + 1`. -/
def energy (J : ℕ) (o e : ℝ) : ℝ :=
  ∑' n : ℕ, residual J o e ((n : ℝ) + 1) ^ 2 /
    (((n : ℝ) + 1) * ((n : ℝ) + 2))

/-- Complete signed cross energy of two actual repaired sources. -/
def crossEnergy (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ) : ℝ :=
  ∑' n : ℕ, (residual J o₁ e₁ ((n : ℝ) + 1) *
    residual J o₂ e₂ ((n : ℝ) + 1)) /
    (((n : ℝ) + 1) * ((n : ℝ) + 2))

theorem integrableOn_inverse_square :
    IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioi 1) := by
  simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat] using
    (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := (1 : ℝ))
      (by norm_num) (by norm_num))

/-- An integrable dominating function on the full half-line, with no truncation. -/
theorem bounded_div_square_integrable {f : ℝ → ℝ} {B : ℝ}
    (hf : Measurable f) (hbound : ∀ x, |f x| ≤ B) :
    IntegrableOn (fun x : ℝ => f x / x ^ 2) (Set.Ioi 1) := by
  apply (integrableOn_inverse_square.const_mul B).mono'
    (hf.div (measurable_id.pow_const 2)).aestronglyMeasurable
  filter_upwards [] with x
  change |f x / x ^ 2| ≤ B * (x ^ 2)⁻¹
  simp only [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg x)]
  simpa only [div_eq_mul_inv] using
    div_le_div_of_nonneg_right (hbound x) (sq_nonneg x)

/-- Exact positive-cell weight for real Lebesgue measure. -/
theorem integral_inverse_square_unit_cell (k : ℝ) (hk : 0 < k) :
    (∫ x in k..k + 1, (x ^ 2)⁻¹) = 1 / (k * (k + 1)) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc k (k + 1) := by
    rw [Set.uIcc_of_le (by linarith : k ≤ k + 1)]
    intro h
    linarith [h.1]
  have h := integral_zpow (a := k) (b := k + 1) (n := (-2 : ℤ))
    (Or.inr ⟨by norm_num, hzero⟩)
  norm_num only [zpow_neg, zpow_ofNat, Int.reduceAdd, Int.cast_neg,
    Int.cast_one, zpow_neg_one, div_neg, div_one] at h
  rw [h]
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hk1 : k + 1 ≠ 0 := by linarith
  field_simp
  <;> ring

theorem bounded_step_integral_unit_cell {f : ℝ → ℝ}
    (hstep : ∀ (k : ℕ) (x : ℝ), (k : ℝ) ≤ x → x < (k : ℝ) + 1 →
      f x = f (k : ℝ)) (n : ℕ) :
    (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), f x / x ^ 2) =
      f ((n : ℝ) + 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  calc
    _ = ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2),
        f ((n : ℝ) + 1) * (x ^ 2)⁻¹ := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro x hx
      have hs := hstep (n + 1) x (by push_cast; linarith [hx.1])
        (by push_cast; linarith [hx.2])
      simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
        congrArg (fun y : ℝ => y * (x ^ 2)⁻¹) hs
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      have hk : 0 < (n : ℝ) + 1 := by positivity
      have h := integral_inverse_square_unit_cell ((n : ℝ) + 1) hk
      have he : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [he] at h
      rw [h]
      ring

theorem bounded_step_partial_integral {f : ℝ → ℝ} {B : ℝ}
    (hf : Measurable f) (hbound : ∀ x, |f x| ≤ B)
    (hstep : ∀ (k : ℕ) (x : ℝ), (k : ℝ) ≤ x → x < (k : ℝ) + 1 →
      f x = f (k : ℝ)) (N : ℕ) :
    (∑ n ∈ range N, f ((n : ℝ) + 1) /
      (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
      ∫ x in (1 : ℝ)..((N : ℝ) + 1), f x / x ^ 2 := by
  have hi := bounded_div_square_integrable hf hbound
  have hcell (n : ℕ) : IntervalIntegrable (fun x : ℝ => f x / x ^ 2)
      volume ((n : ℝ) + 1) ((n : ℝ) + 2) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
    apply hi.mono_set
    intro x hx
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact show 1 < x by linarith [hx.1]
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ => f x / x ^ 2) (μ := volume)
    (a := fun n : ℕ => (n : ℝ) + 1) (n := N) (fun n _ => by
      convert hcell n using 1 <;> push_cast <;> ring)
  simpa only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one,
    show ∀ n : ℕ, (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by intro n; ring,
    bounded_step_integral_unit_cell hstep] using h

theorem bounded_step_partial_integral_tendsto {f : ℝ → ℝ} {B : ℝ}
    (hf : Measurable f) (hbound : ∀ x, |f x| ≤ B)
    (hstep : ∀ (k : ℕ) (x : ℝ), (k : ℝ) ≤ x → x < (k : ℝ) + 1 →
      f x = f (k : ℝ)) :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, f ((n : ℝ) + 1) /
      (((n : ℝ) + 1) * ((n : ℝ) + 2))) atTop
      (𝓝 (∫ x : ℝ in Set.Ioi 1, f x / x ^ 2)) := by
  simp_rw [bounded_step_partial_integral hf hbound hstep]
  exact intervalIntegral_tendsto_integral_Ioi 1
    (bounded_div_square_integrable hf hbound)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- Nonnegative bounded unit-step functions have the full expected weighted sum. -/
theorem nonneg_bounded_step_hasSum_integral {f : ℝ → ℝ} {B : ℝ}
    (hf : Measurable f) (hnonneg : ∀ x, 0 ≤ f x) (hbound : ∀ x, |f x| ≤ B)
    (hstep : ∀ (k : ℕ) (x : ℝ), (k : ℝ) ≤ x → x < (k : ℝ) + 1 →
      f x = f (k : ℝ)) :
    HasSum (fun n : ℕ => f ((n : ℝ) + 1) /
      (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      (∫ x : ℝ in Set.Ioi 1, f x / x ^ 2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n =>
    div_nonneg (hnonneg _) (by positivity)) _).mpr
  exact bounded_step_partial_integral_tendsto hf hbound hstep

theorem residual_square_bound (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) (x : ℝ) :
    |residual J o e x ^ 2| ≤ residualBound J o e ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (residual_abs_le_bound J o e hJ heven x) 2

theorem energy_hasSum_integral (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    HasSum (fun n : ℕ => residual J o e ((n : ℝ) + 1) ^ 2 /
      (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      (∫ x : ℝ in Set.Ioi 1, residual J o e x ^ 2 / x ^ 2) := by
  apply nonneg_bounded_step_hasSum_integral
    ((measurable_residual J o e).pow_const 2) (fun x => sq_nonneg _)
    (residual_square_bound J o e hJ heven)
  intro k x hk hx
  rw [residual_unit_cell J o e k x hk hx]

theorem energy_summable (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    Summable (fun n : ℕ => residual J o e ((n : ℝ) + 1) ^ 2 /
      (((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
  (energy_hasSum_integral J o e hJ heven).summable

theorem energy_integrable (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    IntegrableOn (fun x : ℝ => residual J o e x ^ 2 / x ^ 2) (Set.Ioi 1) :=
  bounded_div_square_integrable ((measurable_residual J o e).pow_const 2)
    (residual_square_bound J o e hJ heven)

/-- A05: the entire positive-index energy equals its entire half-line integral. -/
theorem energy_eq_complete_integral (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    energy J o e = ∫ x : ℝ in Set.Ioi 1, residual J o e x ^ 2 / x ^ 2 :=
  (energy_hasSum_integral J o e hJ heven).tsum_eq

theorem energy_nonneg (J : ℕ) (o e : ℝ) : 0 ≤ energy J o e := by
  exact tsum_nonneg (fun n => div_nonneg (sq_nonneg _) (by positivity))

theorem residual_zero (J : ℕ) (o e : ℝ) : residual J o e 0 = 1 := by
  simp [residual]

theorem residual_at_commonPeriod (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    residual J o e (commonPeriod J : ℝ) = 1 := by
  simpa only [zero_add, residual_zero] using (residual_periodic J o e hJ heven) 0

/-- Strict positivity is witnessed by an actual nonzero residual cell. -/
theorem energy_pos (J : ℕ) (o e : ℝ) (hJ : 0 < J) (heven : Even J) :
    0 < energy J o e := by
  apply (energy_summable J o e hJ heven).tsum_pos
    (fun n => div_nonneg (sq_nonneg _) (by positivity)) (commonPeriod J - 1)
  have hp : commonPeriod J - 1 + 1 = commonPeriod J := by
    have h := commonPeriod_pos J
    omega
  have hpcast : ((commonPeriod J - 1 : ℕ) : ℝ) + 1 = (commonPeriod J : ℝ) := by
    exact_mod_cast hp
  rw [hpcast, residual_at_commonPeriod J o e hJ heven]
  have hp0 : (0 : ℝ) < commonPeriod J := by exact_mod_cast commonPeriod_pos J
  positivity

theorem residual_cross_abs_bound (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ)
    (hJ : 0 < J) (heven : Even J) (x : ℝ) :
    |residual J o₁ e₁ x * residual J o₂ e₂ x| ≤
      residualBound J o₁ e₁ * residualBound J o₂ e₂ := by
  rw [abs_mul]
  exact mul_le_mul (residual_abs_le_bound J o₁ e₁ hJ heven x)
    (residual_abs_le_bound J o₂ e₂ hJ heven x) (abs_nonneg _)
    (residualBound_pos J o₁ e₁).le

/-- Absolute summability of every signed pair of actual source residuals. -/
theorem cross_energy_summable_abs (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    Summable (fun n : ℕ => |(residual J o₁ e₁ ((n : ℝ) + 1) *
      residual J o₂ e₂ ((n : ℝ) + 1)) /
      (((n : ℝ) + 1) * ((n : ℝ) + 2))|) := by
  have hm : Measurable (fun x => |residual J o₁ e₁ x * residual J o₂ e₂ x|) := by
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using
      ((measurable_residual J o₁ e₁).mul (measurable_residual J o₂ e₂)).norm
  have h := nonneg_bounded_step_hasSum_integral hm
    (fun x => abs_nonneg (residual J o₁ e₁ x * residual J o₂ e₂ x))
    (fun x => by
      rw [abs_abs]
      exact residual_cross_abs_bound J o₁ e₁ o₂ e₂ hJ heven x)
    (fun k x hk hx => by
      rw [residual_unit_cell J o₁ e₁ k x hk hx,
        residual_unit_cell J o₂ e₂ k x hk hx])
  convert h.summable using 1
  ext n
  rw [abs_div, abs_of_pos (by positivity :
    0 < ((n : ℝ) + 1) * ((n : ℝ) + 2))]

theorem cross_energy_summable (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    Summable (fun n : ℕ => (residual J o₁ e₁ ((n : ℝ) + 1) *
      residual J o₂ e₂ ((n : ℝ) + 1)) /
      (((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
  (cross_energy_summable_abs J o₁ e₁ o₂ e₂ hJ heven).of_abs

theorem cross_energy_integrable (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    IntegrableOn (fun x : ℝ => (residual J o₁ e₁ x * residual J o₂ e₂ x) /
      x ^ 2) (Set.Ioi 1) :=
  bounded_div_square_integrable
    ((measurable_residual J o₁ e₁).mul (measurable_residual J o₂ e₂))
    (residual_cross_abs_bound J o₁ e₁ o₂ e₂ hJ heven)

theorem cross_energy_eq_complete_integral (J : ℕ) (o₁ e₁ o₂ e₂ : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    crossEnergy J o₁ e₁ o₂ e₂ =
      ∫ x : ℝ in Set.Ioi 1, (residual J o₁ e₁ x * residual J o₂ e₂ x) / x ^ 2 := by
  apply HasSum.tsum_eq
  apply (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr
  · exact bounded_step_partial_integral_tendsto
      ((measurable_residual J o₁ e₁).mul (measurable_residual J o₂ e₂))
      (residual_cross_abs_bound J o₁ e₁ o₂ e₂ hJ heven)
      (fun k x hk hx => by
        rw [residual_unit_cell J o₁ e₁ k x hk hx,
          residual_unit_cell J o₂ e₂ k x hk hx])
  · simpa only [Real.norm_eq_abs] using
      cross_energy_summable_abs J o₁ e₁ o₂ e₂ hJ heven

end Zeta23.Step4Compression.Native.ExactPrefixEnergy
