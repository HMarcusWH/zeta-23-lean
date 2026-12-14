import Zeta23.Step4Compression.Native.S5.LocalRamp
import Zeta23.Step4Compression.Native.S5.SourceIdentity
import Zeta23.Step4Compression.Native.S5.WindowGeometry
import Zeta23.Step4Compression.Native.S5.ObservationRate
import Zeta23.OPICAFollowup.NativeWindowRate
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
open Zeta23.CCM Zeta23.OPICAFollowup Zeta23.OPICARound6.PrimeDeficit
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5Prefix
namespace Zeta23.Step4Compression.Native.S5

def literalNormalizedRamp (t : ℝ) : ℝ := exp (-t/2)*literalG (exp t)

def literalAbsWindow (C T : ℝ) : ℝ :=
  ∫ t in Icc (T-C*log T) T, |literalNormalizedRamp t|

theorem normalized_literal_continuous : Continuous literalNormalizedRamp := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let f (t : ℝ) := (∑ n ∈ Finset.Icc 1 (Nat.floor (exp (u+1))),
    nativePrimeCoefficient n*green 1 (t-log n))+literalRampBackground t
  have hc : Continuous f := by
    unfold f
    apply Continuous.add
    · exact continuous_finsetSum _ (fun n _=>continuous_const.mul
        ((causal_green_nonneg_monotone 1 le_rfl).1.comp
          (continuous_id.sub continuous_const)))
    · exact background_continuous literal_ramp_background_legal
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_le_nhds (show u<u+1 by linarith)] with t ht
  exact normalized_ramp_fixed_green_history t (u+1) ht

/-- Boundedness is on the actual compact source, not a bound for its
arithmetic lattice history. -/
theorem source_family_uniform_abs_bound (j : ℕ) :
    ∃ M : ℝ,0≤M ∧ ∀ v : ℝ,|sourceOrderFamily j v|≤M := by
  have hb : BddAbove ((fun v : ℝ=>|sourceOrderFamily j v|) ''
      Icc (-UniversalSinc.fixedScale) UniversalSinc.fixedScale) :=
    (isCompact_Icc.image (sourceFamily_contDiff j).continuous.abs).bddAbove
  obtain ⟨M,hM⟩ := hb
  refine ⟨max M 0,le_max_right _ _,fun v=>?_⟩
  by_cases hv : v∈Icc (-UniversalSinc.fixedScale) UniversalSinc.fixedScale
  · exact (hM ⟨v,hv,rfl⟩).trans (le_max_left _ _)
  · simp [sourceFamily_supported j v hv]

/-- Compact support reduces the full convolution to the observed physical
window. The Lebesgue translation/reflection change of variables is exact. -/
theorem convolution_abs_le_window (J H : ℝ→ℝ) (s U V t M : ℝ)
    (hM : 0≤M) (hJ : ∀ v,|J v|≤M)
    (hzero : ∀ v∉Icc (-s) s,J v=0)
    (hH : IntegrableOn (fun u=>|H u|) (Icc U V))
    (hwin : ∀ v∈Icc (-s) s,t-v∈Icc U V) :
    |∫ v : ℝ,J v*H (t-v)|≤M*∫ u in Icc U V,|H u| := by
  let G := (Icc U V).indicator (fun u : ℝ=>|H u|)
  have hGi : Integrable G := (integrable_indicator_iff measurableSet_Icc).2 hH
  have hGti : Integrable (fun v : ℝ=>M*G (t-v)) :=
    (hGi.comp_sub_left t).const_mul M
  have hG0 (u : ℝ) : 0≤G u := by
    by_cases hu : u∈Icc U V <;> simp [G,hu]
  calc
    _ ≤ ∫ v : ℝ,|J v*H (t-v)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun v : ℝ=>J v*H (t-v)))
    _ ≤ ∫ v : ℝ,M*G (t-v) := by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>abs_nonneg _)) hGti
      apply Eventually.of_forall
      intro v
      change |J v * H (t - v)| ≤ M * G (t - v)
      by_cases hv : v∈Icc (-s) s
      · rw [show G (t-v)=|H (t-v)| by simp [G,hwin v hv],abs_mul]
        exact mul_le_mul_of_nonneg_right (hJ v) (abs_nonneg _)
      · rw [hzero v hv,zero_mul,abs_zero]
        exact mul_nonneg hM (hG0 _)
    _ = _ := by
      rw [integral_const_mul,integral_sub_left_eq_self G volume t]
      unfold G
      rw [integral_indicator measurableSet_Icc]

theorem log_div_self_atTop_zero :
    Tendsto (fun T : ℝ=>log T/T) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

/-- A nonnegative eventually linearly bounded price has zero logarithmic
rate. The constant and rate normalization are kept explicit. -/
theorem log_rate_linear_majorant (f : ℝ→ℝ) (K : ℝ) (hK : 0≤K)
    (h : ∀ᶠ T : ℝ in atTop,0≤f T ∧ f T≤K*T) :
    Tendsto (fun T=>log (1+f T)/T) atTop (𝓝 0) := by
  have hu : Tendsto (fun T : ℝ=>log (1+K)/T+log T/T) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_id : Tendsto (fun T : ℝ=>T) atTop atTop)).add log_div_self_atTop_zero
  have hlo : Tendsto (fun _ : ℝ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hu
  · filter_upwards [h,eventually_ge_atTop (1:ℝ)] with T ht hT
    exact div_nonneg (log_nonneg (by linarith [ht.1])) (by linarith)
  · filter_upwards [h,eventually_ge_atTop (1:ℝ)] with T ht hT
    have hT0 : 0<T := by linarith
    have hh : 1+f T≤(1+K)*T := by linarith [ht.2]
    have hl := Real.log_le_log (by linarith [ht.1] : 0<1+f T) hh
    rw [Real.log_mul (by positivity : (1+K)≠0) hT0.ne'] at hl
    simpa only [add_div] using div_le_div_of_nonneg_right hl hT0.le

theorem literal_window_start_eventually (C : ℝ) :
    ∀ᶠ T : ℝ in atTop,log 2≤T-C*log T := by
  have hlim : Tendsto (fun T : ℝ=>C*(log T/T)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul log_div_self_atTop_zero
  have hev := hlim.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [hev,eventually_ge_atTop (max 1 (2*log 2))] with T ht hT
  have hpos : 0<T := by linarith [(le_max_left (1:ℝ) (2*log 2)).trans hT]
  have hlt : C*log T/T<1/2 := by simpa only [mul_div_assoc] using ht
  have hh := (div_lt_iff₀ hpos).mp hlt
  linarith [(le_max_right (1:ℝ) (2*log 2)).trans hT]

/-- S5.02c: the exact absolute short-window rate of the literal normalized
ramp. The lower estimate is taken on one padded inner native window.
This consumes the existing native window-rate theorem, which still
requires its independent dependency audit. -/
theorem literal_abs_short_window_rate (C : ℝ) (hC : 1<C) :
    Tendsto (fun T : ℝ=>log (1+(∫ t in Icc (T-C*log T) T,
      |exp (-t/2)*literalG (exp t)|))/T) atTop
      (𝓝 Zeta23.OPICATerminal.displacement) := by
  let a := Zeta23.OPICATerminal.displacement
  let C' : ℝ := (C+1)/2
  have hC' : 1<C' := by dsimp [C']; linarith
  have hCC : C'<C := by dsimp [C']; linarith
  let s := UniversalSinc.fixedScale
  have hs : 0 ≤ s := by norm_num [s,UniversalSinc.fixedScale]
  obtain ⟨M,hM,hsource⟩ := source_family_uniform_abs_bound 1
  obtain ⟨K,hK,henvelope⟩ := normalized_literal_envelope
  let A := literalAbsWindow C
  let E (T : ℝ) := nativeWindowEnergy 0 C' (T-s)
  let L (T : ℝ) := (M^2*C')*log (T-s)
  let U (T : ℝ) := (K*C)*log T
  have ha : 0≤a := Zeta23.OPICATerminal.displacement_nonneg
  have hgeom := inner_log_window_support C C' hC' hCC
  have hgeom' : ∀ᶠ T : ℝ in atTop, 0<T-s ∧
      ∀ t∈Icc (T-s-C'*log (T-s)) (T-s),∀ v∈Icc (-s) s,
        t+v∈Icc (T-C*log T) T := by
    simpa only [s,UniversalSinc.fixedScale] using hgeom.1
  have hratio : Tendsto (fun T : ℝ=>(T-s)/T) atTop (𝓝 1) := by
    simpa only [s,UniversalSinc.fixedScale] using hgeom.2
  have hshift : Tendsto (fun T : ℝ=>T-s) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+s)] with T hT
    linarith
  have hE0 : Tendsto (fun T : ℝ=>log (1+E T)/(2*(T-s))) atTop (𝓝 a) := by
    simpa [E,nativeWindowEnergy,a,native_displacement_eq_terminal,Function.comp_def] using
      (native_fixed_source_window_rate 0 C' hC').comp hshift
  have hE : Tendsto (fun T=>log (1+E T)/(2*T)) atTop (𝓝 a) := by
    have hprod := hE0.mul hratio
    apply (show Tendsto (fun T=>log (1+E T)/(2*(T-s))*((T-s)/T))
      atTop (𝓝 a) by simpa using hprod).congr'
    filter_upwards [eventually_ge_atTop (1+s)] with T ht
    have hT : T≠0 := by linarith
    have hS : T-s≠0 := by linarith
    field_simp [hT,hS]
  have hL : Tendsto (fun T=>log (1+L T)/T) atTop (𝓝 0) := by
    apply log_rate_linear_majorant L (M^2*C') (by positivity)
    filter_upwards [eventually_ge_atTop (1+s)] with T ht
    have hS : 1≤T-s := by linarith
    refine ⟨mul_nonneg (by positivity) (log_nonneg hS),?_⟩
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_self (by linarith : 0≤T-s)).trans (by linarith)) (by positivity)
  have hU : Tendsto (fun T=>log (1+U T)/T) atTop (𝓝 0) := by
    apply log_rate_linear_majorant U (K*C) (by positivity)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    exact ⟨mul_nonneg (by positivity) (log_nonneg ht),
      mul_le_mul_of_nonneg_left (Real.log_le_self (by linarith)) (by positivity)⟩
  change Tendsto (fun T=>log (1+A T)/T) atTop (𝓝 a)
  apply log_rate_of_norm_first_observation A E L U a ha _ hL hU hE
  filter_upwards [hgeom',literal_window_start_eventually C,eventually_ge_atTop (1+s)]
    with T hg hstart hT
  have hT1 : 1≤T := by linarith
  have hS1 : 1≤T-s := by linarith
  have hAT : 0≤A T := integral_nonneg (fun _=>abs_nonneg _)
  have hLi : 0≤L T := mul_nonneg (by positivity) (log_nonneg hS1)
  have hUi : 0≤U T := mul_nonneg (by positivity) (log_nonneg hT1)
  refine ⟨hAT,nativeWindowEnergy_nonneg _ _ _,hLi,hUi,?_,?_⟩
  · have hJ (t : ℝ) (ht : t∈Icc (T-s-C'*log (T-s)) (T-s)) :
        |primeFieldFamily 0 t|≤M*A T := by
      rw [native_field_eq_ramp_convolution]
      apply convolution_abs_le_window (sourceOrderFamily 1) literalNormalizedRamp
        s (T-C*log T) T t M hM hsource (sourceFamily_supported 1)
        (normalized_literal_continuous.continuousOn.abs.integrableOn_compact isCompact_Icc)
      intro v hv
      have hv' : -v∈Icc (-s) s := ⟨by linarith [hv.2],by linarith [hv.1]⟩
      simpa only [sub_eq_add_neg] using hg.2 t ht (-v) hv'
    have hI : T-s-C'*log (T-s)≤T-s :=
      sub_le_self _ (mul_nonneg (by linarith) (log_nonneg hS1))
    change (∫ t in Icc (T-s-C'*log (T-s)) (T-s),|primeFieldFamily 0 t|^2)
      ≤ L T*(A T)^2
    calc
      _ ≤ ∫ t in Icc (T-s-C'*log (T-s)) (T-s),(M*A T)^2 := by
        apply setIntegral_mono_on (nativeWindowEnergy_integrable 0 C' (T-s))
          (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
        intro t ht
        exact pow_le_pow_left₀ (abs_nonneg _) (hJ t ht) 2
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hI,
          intervalIntegral.integral_const,smul_eq_mul]
        dsimp [L]
        ring
  · have hI : T-C*log T≤T := sub_le_self _ (mul_nonneg (by linarith) (log_nonneg hT1))
    change (∫ t in Icc (T-C*log T) T,|literalNormalizedRamp t|)≤exp (a*T)*U T
    calc
      _ ≤ ∫ t in Icc (T-C*log T) T,K*exp (a*T) := by
        apply setIntegral_mono_on
          (normalized_literal_continuous.continuousOn.abs.integrableOn_compact isCompact_Icc)
          (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
        intro t ht
        exact (henvelope t (hstart.trans ht.1)).trans
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha)) hK)
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hI,
          intervalIntegral.integral_const,smul_eq_mul]
        dsimp [U]
        ring

end Zeta23.Step4Compression.Native.S5
