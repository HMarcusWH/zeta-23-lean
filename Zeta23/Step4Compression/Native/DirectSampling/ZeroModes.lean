import Zeta23.OPICAFollowup.NativeSourceFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
open Zeta23.CCM Zeta23.OPICAFollowup
namespace Zeta23.Step4Compression.Native.DirectSampling

/-- The two actual functions arising from the integer-drive sampling
change of variables, extended by zero to the nonpositive half-line. -/
def samplingG0 (v : ℝ) : ℝ :=
  if 0<v then v^(-1/2:ℝ)*sourceOrderFamily 0 (-log v) else 0

def samplingG1 (v : ℝ) : ℝ := log v*samplingG0 v

theorem sampling_g0_continuous_on_positive :
    ContinuousOn samplingG0 (Ioi 0) := by
  intro v hv
  have hp : 0<v := hv
  have hc : ContinuousAt (fun x : ℝ=>x^(-1/2:ℝ)*
      sourceOrderFamily 0 (-log x)) v :=
    (Real.continuousAt_rpow_const v _ (Or.inl hp.ne')).mul
      ((sourceFamily_contDiff 0).continuous.continuousAt.comp
        (Real.continuousAt_log hp.ne').neg)
  apply (hc.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hp] with x hx
  simp [samplingG0,show 0<x from hx]

theorem sampling_g1_continuous_on_positive :
    ContinuousOn samplingG1 (Ioi 0) := by
  apply ContinuousOn.mul _ sampling_g0_continuous_on_positive
  intro v hv
  exact (Real.continuousAt_log (ne_of_gt hv)).continuousWithinAt

theorem sampling_g0_supported :
    ∀ v∉Icc (exp (-UniversalSinc.fixedScale)) (exp UniversalSinc.fixedScale),
      samplingG0 v=0 := by
  intro v hv
  by_cases hp : 0<v
  · have hs : -log v∉Icc (-UniversalSinc.fixedScale) UniversalSinc.fixedScale := by
      intro hm
      apply hv
      have hlo : -UniversalSinc.fixedScale≤log v := by linarith [hm.2]
      have hhi : log v≤UniversalSinc.fixedScale := by linarith [hm.1]
      exact ⟨by simpa [Real.exp_log hp] using Real.exp_le_exp.mpr hlo,
        by simpa [Real.exp_log hp] using Real.exp_le_exp.mpr hhi⟩
    simp [samplingG0,hp,sourceFamily_supported 0 _ hs]
  · simp [samplingG0,hp]

theorem sampling_g1_supported :
    ∀ v∉Icc (exp (-UniversalSinc.fixedScale)) (exp UniversalSinc.fixedScale),
      samplingG1 v=0 := by
  intro v hv
  simp [samplingG1,sampling_g0_supported v hv]

theorem sampling_g0_exp_neg (u : ℝ) :
    samplingG0 (exp (-u))*exp (-u)=exp (-u/2)*sourceOrderFamily 0 u := by
  rw [samplingG0,if_pos (exp_pos _),Real.rpow_def_of_pos (exp_pos _),Real.log_exp,neg_neg]
  rw [show -u*(-1/2:ℝ)=u/2 by ring]
  calc
    _ = (exp (u/2)*exp (-u))*sourceOrderFamily 0 u := by ring
    _ = _ := by rw [←Real.exp_add,show u/2 + -u= -u/2 by ring]

theorem sampling_g1_exp_neg (u : ℝ) :
    samplingG1 (exp (-u))*exp (-u)= -u*exp (-u/2)*sourceOrderFamily 0 u := by
  unfold samplingG1
  rw [Real.log_exp, mul_assoc,sampling_g0_exp_neg]
  ring

/-- Exact change of variable for a function supported in the positive
sampling interval. Reverse orientation and the exponential Jacobian
are both included. -/
theorem sampling_integral_substitution (g : ℝ→ℝ)
    (hc : ContinuousOn g (Ioi 0))
    (hz : ∀ v∉Icc (exp (-UniversalSinc.fixedScale)) (exp UniversalSinc.fixedScale),g v=0) :
    (∫ v : ℝ,g v)=
      ∫ u in Icc (-UniversalSinc.fixedScale) UniversalSinc.fixedScale,
        g (exp (-u))*exp (-u) := by
  let s := UniversalSinc.fixedScale
  have hs : 0≤s := by norm_num [s,UniversalSinc.fixedScale]
  have hI : -s≤s := by linarith
  have hE : exp (-s)≤exp s := exp_le_exp.mpr hI
  have hd : ∀ u∈uIcc (-s) s,HasDerivAt (fun u : ℝ=>exp (-u)) (-exp (-u)) u := by
    intro u hu
    simpa using (hasDerivAt_id u).neg.exp
  have hdc : ContinuousOn (fun u : ℝ=>-exp (-u)) (uIcc (-s) s) := by fun_prop
  have hgc : ContinuousOn g ((fun u : ℝ=>exp (-u)) '' uIcc (-s) s) := by
    apply hc.mono
    rintro v ⟨u,hu,rfl⟩
    exact exp_pos _
  have hsub := intervalIntegral.integral_comp_mul_deriv' hd hdc hgc
  have hsub' : (∫ u in (-s)..s,-(g (exp (-u))*exp (-u))) =
      ∫ v in exp s..exp (-s),g v := by
    simpa [Function.comp_def,neg_neg,mul_neg] using hsub
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_symm (f := g) (a := exp (-s)) (b := exp s)] at hsub'
  have heq : (∫ u in (-s)..s,g (exp (-u))*exp (-u)) =
      ∫ v in exp (-s)..exp s,g v := by linarith only [hsub']
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hE,←heq,
    intervalIntegral.integral_of_le hI,←integral_Icc_eq_integral_Ioc]

/-- N01: both zero Fourier modes vanish on the original source.
The two killed moments are inherited from the actual source family,
not postulated as conditions on an auxiliary bump. -/
theorem native_integer_sampling_zero_modes :
    (∫ v : ℝ,samplingG0 v)=0 ∧ (∫ v : ℝ,samplingG1 v)=0 := by
  have h0 := (sourceFamily_elementary_moments 0 0 (by omega)).2
  have h1 := (sourceFamily_elementary_moments 0 1 (by omega)).2
  have hz0 : ∀ u∉Icc (-UniversalSinc.fixedScale) UniversalSinc.fixedScale,
      exp (-u/2)*sourceOrderFamily 0 u=0 := by
    intro u hu
    simp [sourceFamily_supported 0 u hu]
  have hz1 : ∀ u∉Icc (-UniversalSinc.fixedScale) UniversalSinc.fixedScale,
      -u*exp (-u/2)*sourceOrderFamily 0 u=0 := by
    intro u hu
    simp [sourceFamily_supported 0 u hu]
  constructor
  · rw [sampling_integral_substitution samplingG0 sampling_g0_continuous_on_positive
      sampling_g0_supported]
    simp_rw [sampling_g0_exp_neg]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz0]
    have he : (fun u : ℝ=>exp (-u/2)*sourceOrderFamily 0 u)=
        fun u=>u^0*exp ((-1/2:ℝ)*u)*sourceOrderFamily 0 u := by
      funext u
      rw [show -u/2=(-1/2:ℝ)*u by ring]
      simp
    rw [he,←sourceWeightedMoment,h0]
  · rw [sampling_integral_substitution samplingG1 sampling_g1_continuous_on_positive
      sampling_g1_supported]
    simp_rw [sampling_g1_exp_neg]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1]
    have he : (fun u : ℝ=>-u*exp (-u/2)*sourceOrderFamily 0 u)=
        fun u=>-(u^1*exp ((-1/2:ℝ)*u)*sourceOrderFamily 0 u) := by
      funext u
      rw [show -u/2=(-1/2:ℝ)*u by ring]
      ring
    rw [he,integral_neg,←sourceWeightedMoment,h1,neg_zero]

end Zeta23.Step4Compression.Native.DirectSampling
