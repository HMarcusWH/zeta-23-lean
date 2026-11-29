import Zeta23.OPICATerminal.Analytic.LandauTheorems.mellinGchiModOne
import Zeta23.OPICATerminal.Energy
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Abel normalization of the literal prime ramp

The right-hand Laurent normalization at the pole of zeta determines the
limit of the literal ramp divided by its argument, whenever that limit exists.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open Zeta23.OPICARound6.PrimeDeficit (literalG)

namespace Zeta23.OPICATerminal.LiteralRampBound

private def abelWeight (ε x : ℝ) : ℝ := ε * x ^ (-1 - ε)

private theorem abelWeight_nonneg {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    0 ≤ abelWeight ε x :=
  mul_nonneg hε.le (Real.rpow_nonneg hx _)

private theorem abelWeight_integrableOn {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    IntegrableOn (abelWeight ε) (Ioi T) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - ε < -1) hT).const_mul ε

private theorem abelWeight_Ioi {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ∫ x in Ioi T, abelWeight ε x = T ^ (-ε) := by
  unfold abelWeight
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -1 - ε < -1) hT,
    show -1 - ε + 1 = -ε by ring]
  field_simp [hε.ne']

private theorem abelWeight_Ioc {ε T : ℝ} (hε : 0 < ε) (hT : 1 ≤ T) :
    ∫ x in Ioc 1 T, abelWeight ε x = 1 - T ^ (-ε) := by
  have hmass := setIntegral_union (f := abelWeight ε) (μ := volume) (s := Ioc 1 T) (t := Ioi T)
    (disjoint_left.2 fun _ hx ht => (not_lt_of_ge hx.2) ht)
    measurableSet_Ioi
    ((abelWeight_integrableOn hε zero_lt_one).mono_set (Ioc_subset_Ioi_self : Ioc 1 T ⊆ Ioi 1))
    (abelWeight_integrableOn hε (zero_lt_one.trans_le hT))
  rw [Ioc_union_Ioi_eq_Ioi hT, abelWeight_Ioi hε zero_lt_one,
    abelWeight_Ioi hε (zero_lt_one.trans_le hT), Real.one_rpow] at hmass
  linarith

/-- The normalized power average of a function with a finite limit has the
same limit. Local continuity supplies an integrable contribution on every
initial interval, whose power-average mass tends to zero. -/
theorem abel_average_tendsto_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hcont : ∀ T : ℝ, 1 ≤ T → ContinuousOn f (Icc 1 T))
    (hlim : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun ε : ℝ => ε * ∫ x in Ioi (1 : ℝ), f x * x ^ (-1 - ε))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hc : ContinuousOn (fun x => f x - L) (Ioi (1 : ℝ)) := by
    intro x hx
    have hx' : 1 < x := hx
    have hT : 1 ≤ x + 1 := by linarith
    have hmem : x ∈ Icc (1 : ℝ) (x + 1) := ⟨hx'.le, by linarith⟩
    exact (((hcont _ hT).sub continuousOn_const) x hmem).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds
        (mem_of_superset (Ioo_mem_nhds hx (lt_add_of_pos_right x zero_lt_one)) Ioo_subset_Icc_self))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim (δ / 2) (by positivity))
  let T := max 1 M
  have hT : 1 ≤ T := le_max_left _ _
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (((hcont T hT).sub continuousOn_const).norm : ContinuousOn (fun x => ‖f x - L‖) (Icc 1 T))
  have hCT : ∀ x ∈ Ioc 1 T, ‖f x - L‖ ≤ C := fun x hx =>
    hC (mem_image_of_mem _ ⟨hx.1.le, hx.2⟩)
  have hMT : ∀ x ∈ Ioi T, ‖f x - L‖ ≤ δ / 2 := by
    intro x hx
    have hx' : T < x := hx
    have h := hM x ((le_max_right 1 M).trans hx'.le)
    exact (show ‖f x - L‖ < δ / 2 by simpa [Real.dist_eq, Real.norm_eq_abs] using h).le
  have hmassLimit : Tendsto (fun ε : ℝ => C * (1 - T ^ (-ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Continuous fun ε : ℝ => T ^ (-ε) :=
      (Real.continuous_const_rpow (ne_of_gt hT₀)).comp continuous_neg
    have hmass : Continuous fun ε : ℝ => C * (1 - T ^ (-ε)) :=
      (continuous_const.sub hpow).const_mul C
    simpa using
      (hmass.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsmall := (tendsto_order.1 hmassLimit).2 (δ / 2) (by positivity)
  filter_upwards [eventually_mem_nhdsWithin, hsmall] with ε hε hsmallε
  have hε₀ : 0 < ε := hε
  have hw := abelWeight_integrableOn hε₀ zero_lt_one
  have hprod : IntegrableOn (fun x => (f x - L) * abelWeight ε x) (Ioi 1) := by
    refine Integrable.mono' (hw.const_mul (max C (δ / 2))) ?_ ?_
    · exact (hc.aestronglyMeasurable measurableSet_Ioi).mul hw.1
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      have hx₀ : 0 < x := zero_lt_one.trans (show 1 < x from hx)
      have hw₀ := abelWeight_nonneg hε₀ hx₀.le
      rw [norm_mul, Real.norm_of_nonneg hw₀]
      refine mul_le_mul_of_nonneg_right ?_ hw₀
      rcases le_or_gt x T with h | h
      · exact (hCT x ⟨hx, h⟩).trans (le_max_left _ _)
      · exact (hMT x h).trans (le_max_right _ _)
  have hprodIoc := hprod.mono_set (Ioc_subset_Ioi_self : Ioc 1 T ⊆ Ioi 1)
  have hprodIoi := hprod.mono_set (Ioi_subset_Ioi hT)
  have hbound {s : Set ℝ} {A : ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ioi 1)
      (hA : ∀ x ∈ s, ‖f x - L‖ ≤ A) :
      ‖∫ x in s, (f x - L) * abelWeight ε x‖ ≤ A * ∫ x in s, abelWeight ε x := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae (hprod.mono_set hsub).norm ((hw.mono_set hsub).const_mul A) ?_
    refine ae_restrict_of_forall_mem hs fun x hx => ?_
    have hx₀ : 0 < x := zero_lt_one.trans (show 1 < x from hsub hx)
    have hw₀ := abelWeight_nonneg hε₀ hx₀.le
    change ‖(f x - L) * abelWeight ε x‖ ≤ A * abelWeight ε x
    rw [norm_mul, Real.norm_of_nonneg hw₀]
    exact mul_le_mul_of_nonneg_right (hA x hx) hw₀
  have hs := setIntegral_union (s := Ioc 1 T) (t := Ioi T)
    (disjoint_left.2 fun _ hx ht => (not_lt_of_ge hx.2) ht)
    measurableSet_Ioi hprodIoc hprodIoi
  rw [Ioc_union_Ioi_eq_Ioi hT] at hs
  have hm : ∫ x in Ioi (1 : ℝ), abelWeight ε x = 1 := by
    rw [abelWeight_Ioi hε₀ zero_lt_one, Real.one_rpow]
  have havg : (ε * ∫ x in Ioi (1 : ℝ), f x * x ^ (-1 - ε)) - L =
      ∫ x in Ioi (1 : ℝ), (f x - L) * abelWeight ε x := by
    have hsum := integral_add hprod (hw.const_mul L)
    have heq (x : ℝ) : (f x - L) * abelWeight ε x + L * abelWeight ε x =
        ε * (f x * x ^ (-1 - ε)) := by
      unfold abelWeight
      ring
    simp_rw [heq] at hsum
    rw [integral_const_mul, integral_const_mul, hm, mul_one] at hsum
    linarith
  rw [Real.dist_eq, ← Real.norm_eq_abs, havg, hs]
  refine (norm_add_le _ _).trans_lt ?_
  have hi := hbound measurableSet_Ioc Ioc_subset_Ioi_self hCT
  have ht := hbound measurableSet_Ioi (Ioi_subset_Ioi hT) hMT
  rw [abelWeight_Ioc hε₀ hT] at hi
  rw [abelWeight_Ioi hε₀ hT₀] at ht
  have hp : T ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (neg_nonpos.mpr hε₀.le)
  have he := mul_le_mul_of_nonneg_left hp (show 0 ≤ δ / 2 by positivity)
  linarith

/-- At level one the complex principal source is the real literal ramp, with
the same prime powers and the same centering constant. -/
theorem principal_Gchi_eq_literal_complex (x : ℝ) :
    Deduction.Gchi (1 : DirichletCharacter ℂ 1) x = (literalG x : ℂ) := by
  classical
  have hχ (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  rw [OPICAExtractionR1.native_literalG_eq_rampG]
  simp [Deduction.Gchi, Deduction.ramp, OPICAExtractionR1.rampG, hχ, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]

/-- The Abel averages of the literal ramp tend to zero by the first two
Laurent coefficients of zeta at one and the exact level-one Mellin identity. -/
theorem literal_mellin_abel_tendsto_zero :
    Tendsto (fun ε : ℝ => ε * ∫ x in Ioi (1 : ℝ), literalG x / x * x ^ (-1 - ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let s : ℝ → ℂ := fun ε => 1 + (ε : ℂ)
  let normal : ℂ → ℂ := fun z =>
    -(deriv riemannZeta₁ z / riemannZeta₁ z + 1 - (1 + Real.eulerMascheroniConstant) * z) / z
  have hs : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hsc : Continuous s := continuous_const.add Complex.continuous_ofReal
    simpa [s] using (hsc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hsp : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    change s ε ≠ 1
    intro he
    have he' := congrArg Complex.re he
    simp [s] at he'
    exact (show 0 < ε from hε).ne' he'
  have hc : ContinuousAt normal 1 := by
    have hz : ContinuousAt (fun z => deriv riemannZeta₁ z / riemannZeta₁ z) 1 :=
      differentiable_riemannZeta₁.deriv.continuous.continuousAt.div
        differentiable_riemannZeta₁.continuous.continuousAt (by simp)
    unfold normal
    exact ((hz.add continuousAt_const).sub (continuousAt_const.mul continuousAt_id)).neg.div
      continuousAt_id one_ne_zero
  have hzero : normal 1 = 0 := by
    simp [normal, deriv_riemannZeta₁_one, add_comm]
  have hlimit : Tendsto (fun ε => normal (s ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [← hzero]
    exact hc.tendsto.comp hs
  have heq : (fun ε : ℝ => ((ε * ∫ x in Ioi (1 : ℝ), literalG x / x * x ^ (-1 - ε) : ℝ) : ℂ))
      =ᶠ[𝓝[>] (0 : ℝ)] fun ε => normal (s ε) := by
    filter_upwards [eventually_mem_nhdsWithin, hsp.eventually log_deriv_riemannZeta_eq_neg_inv_sub_add]
      with ε hε hlog
    have hε₀ : 0 < ε := hε
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε₀.ne'
    have hsub : s ε - 1 = (ε : ℂ) := by unfold s; ring
    have hz : 1 < (s ε).re := by simpa [s] using hε₀
    have hsource : ∫ x in Ioi (1 : ℝ), (↑(literalG x / x * x ^ (-1 - ε)) : ℂ) =
        ∫ x in Ioi (1 : ℝ), Deduction.Gchi (1 : DirichletCharacter ℂ 1) x *
          (x : ℂ) ^ (-s ε - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx₀ : 0 < x := zero_lt_one.trans (show 1 < x from hx)
      rw [principal_Gchi_eq_literal_complex, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_cpow hx₀.le, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 hx₀.ne'), Complex.cpow_one]
      have hexp : ((-1 - ε : ℝ) : ℂ) = -s ε := by push_cast; unfold s; ring
      rw [hexp, div_mul_eq_mul_div₀, mul_div_assoc]
    rw [Complex.ofReal_mul, ← integral_complex_ofReal, hsource,
      Deduction.mellin_Gchi_modOne _ _ hz, hlog, hsub]
    unfold normal
    have hs0 : s ε ≠ 0 := by
      intro he
      rw [he] at hz
      norm_num at hz
    generalize deriv riemannZeta₁ (s ε) / riemannZeta₁ (s ε) = D
    field_simp [hεC, hs0]
    <;> ring
  have hcomplex := hlimit.congr' heq.symm
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
    (Complex.continuous_re.continuousAt (x := 0)).tendsto.comp hcomplex

/-- Any existing normalized limit of the literal ramp must be zero. -/
theorem literalRamp_normalized_limit_eq_zero {L : ℝ}
    (hlim : Tendsto (fun x : ℝ => literalG x / x) atTop (𝓝 L)) : L = 0 := by
  have hcont (T : ℝ) (_ : 1 ≤ T) : ContinuousOn (fun x : ℝ => literalG x / x) (Icc 1 T) := by
    simp_rw [OPICAExtractionR1.native_literalG_eq_rampG]
    exact (OPICAExtractionR1.rampG_continuousOn_pos zero_lt_one).div continuousOn_id
      (fun _ hx => (zero_lt_one.trans_le hx.1).ne')
  exact tendsto_nhds_unique (abel_average_tendsto_of_tendsto hcont hlim)
    literal_mellin_abel_tendsto_zero

end Zeta23.OPICATerminal.LiteralRampBound
