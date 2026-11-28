import Zeta23.OPICATerminal.Energy
import Zeta23.OPICATerminal.Analytic.LandauTheorems.WindowHypUOfWindowHyp

/-! Positive-energy localization and its shifted logarithmic window. -/
noncomputable section
open Set MeasureTheory Filter
open Zeta23.OPICARound6.PrimeDeficit

namespace Zeta23.OPICATerminal

private def positiveDensity (f : ℝ → ℝ) (x : ℝ) : ℝ := (max (f x) 0)^2 / x^2

/-- The positive energy of a real source on the complete 3/2-power window. -/
def positiveWindowEnergy (f : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∫ x in Y..Y^(3/2 : ℝ), (max (f x) 0)^2 / x^2

theorem positiveWindowEnergy_literal (Y : ℝ) :
    positiveWindowEnergy literalG Y = literalGEnergy Y := rfl

private theorem positive_density_nonneg (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ positiveDensity f x := by
  unfold positiveDensity
  positivity

theorem positive_density_continuousOn {f : ℝ → ℝ} {u v : ℝ} (hu : 0 < u)
    (hcont : ContinuousOn f (Icc u v)) :
    ContinuousOn (fun x => (max (f x) 0)^2 / x^2) (Icc u v) := by
  exact ((hcont.sup continuousOn_const).pow 2).div
    (continuous_id.pow 2).continuousOn
    (fun x hx => pow_ne_zero _ (hu.trans_le hx.1).ne')

theorem positive_window_energy_nonneg {f : ℝ → ℝ} {Y : ℝ} (hY : 2 ≤ Y) :
    0 ≤ positiveWindowEnergy f Y := by
  have hle : Y ≤ Y^(3/2:ℝ) := by
    calc
      Y = Y^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  exact intervalIntegral.integral_nonneg hle (fun x _ => positive_density_nonneg f x)

private theorem positive_weighted_continuousOn {f : ℝ → ℝ} {u v : ℝ}
    (hu : 0 < u) (θ : ℝ) (hcont : ContinuousOn f (Icc u v)) :
    ContinuousOn (fun x => max (f x) 0 * x^(-θ-1:ℝ)) (Icc u v) :=
  (hcont.sup continuousOn_const).mul
    (fun x hx => (Real.continuousAt_rpow_const x _ (Or.inl (hu.trans_le hx.1).ne')).continuousWithinAt)

private theorem positive_weighted_young (f : ℝ → ℝ) {x t θ : ℝ} (hx : 0 < x) (ht : 0 < t) :
    2 * (max (f x) 0 * x^(-θ-1:ℝ)) ≤
      t⁻¹ * positiveDensity f x + t * x^(-2*θ:ℝ) := by
  let A := max (f x) 0 / x
  let B := x^(-θ:ℝ)
  have h : 2*A*B ≤ (A^2 + (t*B)^2)/t :=
    (le_div_iff₀ ht).2 (by nlinarith [sq_nonneg (A-t*B)])
  have hw : x^(-θ-1:ℝ) = x^(-θ:ℝ)/x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  have hB : B^2 = x^(-2*θ:ℝ) := by
    dsimp [B]
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le, show (-θ)*2 = -2*θ by ring]
  have hA : A^2 = positiveDensity f x := by simp [A, positiveDensity, div_pow]
  calc
    _ = 2*A*B := by rw [hw]; dsimp [A, B]; ring
    _ ≤ (A^2+(t*B)^2)/t := h
    _ = t⁻¹*positiveDensity f x+t*x^(-2*θ:ℝ) := by
      rw [mul_pow, hA, hB]
      field_simp [ht.ne']
      <;> ring

private theorem positive_tail_integral_bound {u v θ : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hθ : 1/2 < θ) :
    (∫ x in u..v, x^(-2*θ:ℝ)) ≤ u^(1-2*θ:ℝ)/(2*θ-1) := by
  have h0 : (0:ℝ) ∉ Set.uIcc u v := by
    rw [uIcc_of_le huv]
    intro h
    exact (not_le_of_gt hu) h.1
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  have he : -2*θ+1 = 1-2*θ := by ring
  rw [he]
  have hp : 0 < 2*θ-1 := by linarith
  have hpow : 0 ≤ v^(1-2*θ:ℝ) := Real.rpow_nonneg (hu.le.trans huv) _
  have hden : 1-2*θ ≠ 0 := by linarith
  -- Keep the exponents untouched when changing the denominator's sign.
  have hsign : ∀ A B : ℝ, (B-A)/(1-2*θ) = (A-B)/(2*θ-1) := by
    intro A B
    apply (div_eq_div_iff hden hp.ne').2
    ring
  rw [hsign]
  exact div_le_div_of_nonneg_right (sub_le_self _ hpow) hp.le

/-- If a full window has small positive energy, the later subwindow has
    a one-sided weighted integral at most one. No pointwise upper bound is assumed. -/
theorem later_window_energy_weighted_le_one {f : ℝ → ℝ} {Y c θ h : ℝ} (hY : 2 ≤ Y)
    (hc : 1 ≤ c) (hc' : c ≤ 3/2) (hθ : 1/2 < θ)
    (hcont : ContinuousOn f (Icc Y (Y^(3/2 : ℝ))))
    (hE : positiveWindowEnergy f Y ≤ Y^h)
    (hmargin : (2*θ-1)⁻¹ ≤ Y^(c*(2*θ-1)-h)) :
    (∫ x in Icc (Y^c) (Y^(3/2:ℝ)), max (f x) 0*x^(-θ-1:ℝ)) ≤ 1 := by
  let u := Y^c
  let v := Y^(3/2:ℝ)
  let t := Y^h
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have ht : 0 < t := Real.rpow_pos_of_pos hYpos _
  have hYu : Y ≤ u := by
    calc
      Y = Y^(1:ℝ) := (Real.rpow_one Y).symm
      _ ≤ u := Real.rpow_le_rpow_of_exponent_le hY1 hc
  have huv : u ≤ v := Real.rpow_le_rpow_of_exponent_le hY1 hc'
  have hu : 0 < u := hYpos.trans_le hYu
  have hp : 0 < 2*θ-1 := by linarith
  have hcontSub : ContinuousOn f (Icc u v) :=
    hcont.mono (fun x hx => ⟨hYu.trans hx.1, hx.2⟩)
  have hfull : IntervalIntegrable (positiveDensity f) volume Y v :=
    (positive_density_continuousOn hYpos hcont).intervalIntegrable_of_Icc (hYu.trans huv)
  have hi : IntervalIntegrable (positiveDensity f) volume u v :=
    (positive_density_continuousOn hu hcontSub).intervalIntegrable_of_Icc huv
  have hw : IntervalIntegrable (fun x : ℝ => max (f x) 0 * x^(-θ-1:ℝ)) volume u v :=
    (positive_weighted_continuousOn hu θ hcontSub).intervalIntegrable_of_Icc huv
  have hj : IntervalIntegrable (fun x : ℝ => x^(-2*θ:ℝ)) volume u v :=
    (show ContinuousOn (fun x : ℝ => x^(-2*θ:ℝ)) (Icc u v) from
      fun x hx => (Real.continuousAt_rpow_const x _ (Or.inl (hu.trans_le hx.1).ne')).continuousWithinAt).intervalIntegrable_of_Icc huv
  have hsub : (∫ x in u..v, positiveDensity f x) ≤ t := by
    calc
      _ ≤ ∫ x in Y..v, positiveDensity f x :=
        intervalIntegral.integral_mono_interval hYu huv le_rfl
          (Filter.Eventually.of_forall (positive_density_nonneg f)) hfull
      _ ≤ t := hE
  have htail : t * (∫ x in u..v, x^(-2*θ:ℝ)) ≤ 1 := by
    have he : u^(1-2*θ:ℝ) = Y^(c*(1-2*θ):ℝ) := (Real.rpow_mul hYpos.le _ _).symm
    have hm : (2*θ-1)⁻¹ ≤ Y^(-(h+c*(1-2*θ)):ℝ) := by
      rw [show -(h+c*(1-2*θ)) = c*(2*θ-1)-h by ring]
      exact hmargin
    have hprod : Y^(h+c*(1-2*θ):ℝ) * (2*θ-1)⁻¹ ≤ 1 := by
      calc
        _ ≤ Y^(h+c*(1-2*θ):ℝ) * Y^(-(h+c*(1-2*θ)):ℝ) :=
          mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hYpos.le _)
        _ = 1 := by rw [← Real.rpow_add hYpos, add_neg_cancel, Real.rpow_zero]
    calc
      _ ≤ t*(u^(1-2*θ:ℝ)/(2*θ-1)) :=
        mul_le_mul_of_nonneg_left (positive_tail_integral_bound hu huv hθ) ht.le
      _ = Y^(h+c*(1-2*θ):ℝ)*(2*θ-1)⁻¹ := by
        rw [he, Real.rpow_add hYpos]; dsimp [t]; ring
      _ ≤ 1 := hprod
  have hm := intervalIntegral.integral_mono_on (μ := volume) huv
    (hw.const_mul 2) ((hi.const_mul t⁻¹).add (hj.const_mul t))
    (fun x hx => by
      -- The two integrands are pointwise identical to the Young inequality.
      exact positive_weighted_young f (hu.trans_le hx.1) ht (θ := θ))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi.const_mul t⁻¹) (hj.const_mul t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  have hsmall : t⁻¹*(∫ x in u..v, positiveDensity f x) ≤ 1 := by
    calc
      _ ≤ t⁻¹*t := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.le)
      _ = 1 := inv_mul_cancel₀ ht.ne'
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  linarith


/-- Cofinal small positive-energy windows produce logarithmic windows
for the source shifted by a fixed real parameter. -/
theorem shifted_windowHypU_of_cofinal_energy
    {f : ℝ → ℝ} {b c θ h : ℝ}
    (hcont : ∀ u v : ℝ, 0 < u → ContinuousOn f (Icc u v))
    (_hb : 0 ≤ b) (_hbθ : b < θ) (_hθb : θ-b < 1)
    (hc : 1 < c) (hc' : c < 3/2)
    (hθ : 1/2 < θ) (_hh : 0 < h) (hm : h < c*(2*θ-1))
    (hbad : ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ positiveWindowEnergy f Y ≤ Y^h) :
    Deduction.WindowHypU (fun u => Real.exp (-b*u) * f (Real.exp u))
      (θ-b) ((3/2)/c-1) := by
  intro δ hδ U₀
  have hcpos : 0 < c := by linarith
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hcpos).eventually_ge_atTop (Real.exp U₀))
  obtain ⟨B₂, hB₂⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hm)).eventually_ge_atTop (2*θ-1)⁻¹)
  obtain ⟨Y, hY, hE⟩ := hbad (max B₁ B₂)
  have hY₂ : 2 ≤ Y := (le_max_right _ _).trans hY
  have hYpos : 0 < Y := by linarith
  have hYB : max B₁ B₂ ≤ Y := (le_max_left _ _).trans hY
  let X := Y^c
  have hX : 0 < X := Real.rpow_pos_of_pos hYpos _
  have hX₁ : 1 ≤ X := Real.one_le_rpow (by linarith) hcpos.le
  have hstart : U₀ ≤ Real.log X := by
    rw [← Real.exp_le_exp, Real.exp_log hX]
    exact hB₁ Y ((le_max_left _ _).trans hYB)
  have hwidth : X ^ ((1+((3/2)/c-1)):ℝ) = Y^(3/2:ℝ) := by
    dsimp [X]
    rw [← Real.rpow_mul hYpos.le]
    congr 1
    field_simp [hcpos.ne']
    <;> ring
  let J := Icc (Real.log X) ((1+((3/2)/c-1)) * Real.log X)
  have himage : Real.exp '' J = Icc X (Y^(3/2:ℝ)) := by
    dsimp [J]
    rw [Deduction.windowHypU_of_windowHyp_image, Real.exp_log hX, ← hwidth,
      Real.rpow_def_of_pos hX, mul_comm]
  let R : ℝ → ℝ := fun x => max (f x) 0
  have hweight :
      (fun u : ℝ => |Real.exp u| • (R (Real.exp u) * Real.exp u ^ (-θ-1))) =
        fun u : ℝ => (Real.exp (-b*u) * R (Real.exp u)) * Real.exp (-(θ-b)*u) := by
    rw [Deduction.windowHypU_of_windowHyp_fun]
    funext u
    calc
      _ = R (Real.exp u) * (Real.exp (-b*u) * Real.exp (-(θ-b)*u)) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = _ := by ring
  have hd : ∀ u ∈ J, HasDerivWithinAt Real.exp (Real.exp u) J u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hinj : InjOn Real.exp J := Real.exp_injective.injOn
  have hJ : MeasurableSet J := measurableSet_Icc
  have hphysical :
      IntegrableOn (fun x => R x * x^(-θ-1:ℝ)) (Icc X (Y^(3/2:ℝ))) :=
    (positive_weighted_continuousOn hX θ (hcont X _ hX)).integrableOn_Icc
  refine ⟨Real.log X, hstart, fun u => Real.exp (-b*u) * R (Real.exp u), ?_, ?_, ?_⟩
  · rw [← hweight]
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul hJ hd hinj
      (fun x => R x * x^(-θ-1:ℝ))).1
    rwa [himage]
  · intro u _
    exact ⟨mul_nonneg (Real.exp_pos _).le (le_max_right _ _),
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le⟩
  · have he := integral_image_eq_integral_abs_deriv_smul hJ hd hinj
        (fun x => R x * x^(-θ-1:ℝ))
    rw [himage, hweight] at he
    rw [← he]
    exact (later_window_energy_weighted_le_one hY₂ hc.le hc'.le hθ
      (hcont Y _ hYpos) hE (hB₂ Y ((le_max_right _ _).trans hYB))).trans
      (Real.one_le_exp (mul_nonneg hδ.le (Real.log_nonneg hX₁)))

end Zeta23.OPICATerminal
