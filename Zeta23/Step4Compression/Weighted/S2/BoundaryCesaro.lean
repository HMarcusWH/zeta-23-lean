import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

noncomputable section
open Filter Complex MeasureTheory Set
open scoped Topology Interval

namespace Zeta23.Step4Compression.Weighted.S2.BoundaryCesaro

def wave (ω t : ℝ) : ℂ := Complex.exp ((ω : ℂ) * I * (t : ℂ))

def mean (f : ℝ → ℂ) (L : ℝ) : ℂ :=
  (L : ℂ)⁻¹ * ∫ t in (0 : ℝ)..L, f t

theorem continuous_wave (ω : ℝ) : Continuous (wave ω) := by
  unfold wave
  fun_prop

@[simp] theorem norm_wave (ω t : ℝ) : ‖wave ω t‖ = 1 := by
  rw [wave, Complex.norm_exp]
  simp

@[simp] theorem wave_zero (t : ℝ) : wave 0 t = 1 := by simp [wave]

theorem wave_mul (ω τ t : ℝ) : wave ω t * wave τ t = wave (ω + τ) t := by
  rw [wave, wave, ← Complex.exp_add, wave]
  congr 1
  push_cast
  ring

theorem norm_mean_le {f : ℝ → ℂ} {L C : ℝ} (hL : 0 < L)
    (h : ∀ t ∈ Ioc 0 L, ‖f t‖ ≤ C) : ‖mean f L‖ ≤ C := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := 0) (b := L) (C := C) (by simpa [uIoc_of_le hL.le] using h)
  simp only [sub_zero, abs_of_pos hL] at hi
  calc
    ‖mean f L‖ = L⁻¹ * ‖∫ t in (0 : ℝ)..L, f t‖ := by
      simp [mean, norm_mul, norm_inv, Complex.norm_real, abs_of_pos hL]
    _ ≤ L⁻¹ * (C * L) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hL.le)
    _ = C := by field_simp

theorem norm_mean_wave_le (ω : ℝ) {L : ℝ} (hL : 0 < L) :
    ‖mean (wave ω) L‖ ≤ 1 :=
  norm_mean_le hL (by simp)

theorem norm_mean_wave_le_decay {ω L : ℝ} (hω : ω ≠ 0) (hL : 0 < L) :
    ‖mean (wave ω) L‖ ≤ (2 / |ω|) / L := by
  have hc : (ω : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hω) I_ne_zero
  have hi : (∫ t in (0 : ℝ)..L, wave ω t) =
      (wave ω L - 1) / ((ω : ℂ) * I) := by
    simpa [wave] using (integral_exp_mul_complex (a := 0) (b := L) hc)
  have hnum : ‖wave ω L - 1‖ ≤ 2 := by
    simpa only [norm_wave, norm_one, one_add_one_eq_two] using norm_sub_le (wave ω L) 1
  rw [mean, hi, norm_mul, norm_inv, norm_div]
  simp only [norm_mul, norm_wave, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hL]
  calc
    L⁻¹ * (‖wave ω L - 1‖ / |ω|) ≤ L⁻¹ * (2 / |ω|) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hnum (abs_nonneg ω)) (inv_nonneg.mpr hL.le)
    _ = (2 / |ω|) / L := by ring

theorem mean_wave_tendsto (ω : ℝ) :
    Tendsto (fun L : ℝ => mean (wave ω) L) atTop (𝓝 (if ω = 0 then 1 else 0)) := by
  by_cases hω : ω = 0
  · subst ω
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp [mean, hL.ne', Complex.ofReal_ne_zero.mpr hL.ne']
  · rw [if_neg hω]
    have hdecay : Tendsto (fun L : ℝ => (2 / |ω|) / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply squeeze_zero_norm' _ hdecay
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact norm_mean_wave_le_decay hω hL

def series {ι : Type*} (a : ι → ℂ) (ω : ι → ℝ) (t : ℝ) : ℂ :=
  ∑' i, a i * wave (ω i) t

theorem continuous_series {ι : Type*} (a : ι → ℂ) (ω : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) : Continuous (series a ω) := by
  apply continuous_tsum (fun i => continuous_const.mul (continuous_wave (ω i))) ha
  intro i t
  simp

theorem mean_series {ι : Type*} [Countable ι] (a : ι → ℂ) (ω : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (L : ℝ) :
    mean (series a ω) L = ∑' i, a i * mean (wave (ω i)) L := by
  have hs : HasSum (fun i => ∫ t in (0 : ℝ)..L, a i * wave (ω i) t)
      (∫ t in (0 : ℝ)..L, series a ω t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun i (_ : ℝ) => ‖a i‖)
    · intro i
      exact (continuous_const.mul (continuous_wave (ω i))).aestronglyMeasurable
    · intro i
      exact Filter.Eventually.of_forall (fun t _ => by simp)
    · exact Filter.Eventually.of_forall (fun _ _ => ha)
    · exact intervalIntegrable_const
    · apply Filter.Eventually.of_forall
      intro t _
      apply Summable.hasSum
      apply ha.of_norm_bounded
      intro i
      simp
  have hs' := hs.mul_left ((L : ℂ)⁻¹)
  simpa only [mean, intervalIntegral.integral_const_mul, mul_left_comm] using hs'.tsum_eq.symm

theorem mean_series_tendsto {ι : Type*} [Countable ι] (a : ι → ℂ) (ω : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) :
    Tendsto (fun L : ℝ => mean (series a ω) L) atTop
      (𝓝 (∑' i, if ω i = 0 then a i else 0)) := by
  have hp (i : ι) : Tendsto (fun L : ℝ => a i * mean (wave (ω i)) L) atTop
      (𝓝 (if ω i = 0 then a i else 0)) := by
    simpa only [mul_ite, mul_one, mul_zero] using
      (tendsto_const_nhds (x := a i)).mul (mean_wave_tendsto (ω i))
  have hd : ∀ᶠ L : ℝ in atTop, ∀ i, ‖a i * mean (wave (ω i)) L‖ ≤ ‖a i‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL i
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_mean_wave_le _ hL)
  simpa only [mean_series a ω ha] using tendsto_tsum_of_dominated_convergence ha hp hd

theorem coefficient_extraction {ι : Type*} [Countable ι] (a : ι → ℂ) (ω : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (τ : ℝ) :
    Tendsto (fun L : ℝ => mean (fun t => series a ω t * wave (-τ) t) L) atTop
      (𝓝 (∑' i, if ω i = τ then a i else 0)) := by
  have he (t : ℝ) : series a ω t * wave (-τ) t =
      series a (fun i => ω i - τ) t := by
    simp only [series, ← tsum_mul_right]
    apply tsum_congr
    intro i
    rw [mul_assoc, wave_mul]
    rfl
  simp_rw [he]
  simpa only [sub_eq_zero] using mean_series_tendsto a (fun i => ω i - τ) ha

theorem mean_tendsto_zero_of_tendsto_zero (f : ℝ → ℂ)
    (hloc : ∀ L : ℝ, 0 ≤ L → IntervalIntegrable f volume 0 L)
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (mean f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (hf.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  let B := max A 0
  have hB : 0 ≤ B := le_max_right _ _
  have htail (t : ℝ) (ht : B ≤ t) : ‖f t‖ < ε / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hA t ((le_max_left _ _).trans ht)
  let C := ‖∫ t in (0 : ℝ)..B, f t‖
  have hdecay : Tendsto (fun L : ℝ => C / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hdecay.eventually (Iio_mem_nhds (half_pos hε)),
    eventually_ge_atTop B, eventually_gt_atTop (0 : ℝ)] with L hC hBL hL
  have hlB := (hloc B hB).symm.trans (hloc L hL.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hloc B hB) hlB
  have hI : ‖∫ t in B..L, f t‖ ≤ (ε / 2) * (L - B) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := B) (b := L) (C := ε / 2)
      (fun t ht => by
        have ht' : B < t ∧ t ≤ L := by simpa [uIoc_of_le hBL] using ht
        exact (htail t ht'.1.le).le)
    simpa [abs_of_nonneg (sub_nonneg.mpr hBL)] using this
  have hfull : ‖∫ t in (0 : ℝ)..L, f t‖ ≤ C + (ε / 2) * L := by
    rw [← hsplit]
    apply (norm_add_le _ _).trans
    exact add_le_add le_rfl
      (hI.trans (mul_le_mul_of_nonneg_left (sub_le_self L hB) (half_pos hε).le))
  change dist (mean f L) 0 < ε
  rw [dist_zero_right]
  calc
    ‖mean f L‖ = L⁻¹ * ‖∫ t in (0 : ℝ)..L, f t‖ := by
      simp [mean, norm_mul, norm_inv, Complex.norm_real, abs_of_pos hL]
    _ ≤ L⁻¹ * (C + (ε / 2) * L) :=
      mul_le_mul_of_nonneg_left hfull (inv_nonneg.mpr hL.le)
    _ = C / L + ε / 2 := by field_simp
    _ < ε := by linarith

theorem modulated_mean_tendsto_zero (f : ℝ → ℂ)
    (hloc : ∀ L : ℝ, 0 ≤ L → IntervalIntegrable f volume 0 L)
    (hf : Tendsto f atTop (𝓝 0)) (τ : ℝ) :
    Tendsto (fun L => mean (fun t => f t * wave (-τ) t) L) atTop (𝓝 0) := by
  apply mean_tendsto_zero_of_tendsto_zero
  · intro L hL
    exact (hloc L hL).mul_continuousOn (continuous_wave _).continuousOn
  · have hb : ∀ t : ℝ, ‖f t * wave (-τ) t‖ ≤ ‖f t‖ := by intro t; simp
    exact squeeze_zero_norm hb (by simpa using hf.norm)

end Zeta23.Step4Compression.Weighted.S2.BoundaryCesaro
