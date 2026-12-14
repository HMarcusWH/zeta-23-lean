import Zeta23.Step4Compression.Native.S5.LocalRamp
import Zeta23.Step4Compression.Native.S5.LocalCost
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Real Set MeasureTheory Finset
open scoped BigOperators
open Zeta23.CCM Zeta23.OPICAFollowup Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5

/-- S5.03b: the actual interior native field is unchanged by the local
Green history and subtraction of any admissible exponential-polynomial
background. Equality at the left endpoint is paid by source continuity. -/
theorem local_field_conv_eq_native (j : ℕ) (X t : ℝ)
    (hj : 1≤j) (hX : admissibleX X)
    (hleft : log (firstScale X)≤t-UniversalSinc.fixedScale)
    (hright : t+UniversalSinc.fixedScale≤log X)
    (B : ℝ→ℝ) (hB : background j B) :
    primeFieldFamily 0 t =
      ∫ v : ℝ,sourceOrderFamily j v*(localRamp j X (t-v)-B (t-v)) := by
  classical
  let S := (Finset.Icc 1 (Nat.floor X)).filter (fun n : ℕ => firstScale X < (n : ℝ))
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hA0 : 0<firstScale X := by linarith [hX.2]
  have hfin := finite_green_source_eval j hj S nativePrimeCoefficient t
  have hbi : Integrable (fun v : ℝ=>sourceOrderFamily j v*B (t-v)) :=
    ((sourceFamily_contDiff j).continuous.mul
      ((background_continuous hB).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (sourceFamily_hasCompactSupport j).mul_right
  have he : (fun v : ℝ=>sourceOrderFamily j v*(localRamp j X (t-v)-B (t-v))) =
      fun v : ℝ=>sourceOrderFamily j v*
        (∑ n ∈ S,nativePrimeCoefficient n*green j (t-v-log n))-
        sourceOrderFamily j v*B (t-v) := by
    funext v
    by_cases hv : v∈Set.Icc (-UniversalSinc.fixedScale) UniversalSinc.fixedScale
    · have ht : t-v≤log X := by linarith [hv.1]
      have h := local_ramp_fixed_history j X (t-v) hX0 ht
      have hh : localRamp j X (t-v)=
          ∑ n ∈ S,nativePrimeCoefficient n*green j (t-v-log n) := by
        simpa only [S,Finset.sum_filter,nativePrimeCoefficient] using h
      rw [hh]
      ring
    · simp [sourceFamily_supported j v hv]
  rw [he,integral_sub hfin.1 hbi,hfin.2,
    background_killed_by_source j B hj hB t,sub_zero]
  have ht : t≤log X-UniversalSinc.fixedScale := by linarith
  have hh := prime_field_history_Icc 0 (log X-UniversalSinc.fixedScale) t ht
  have hc : nativeHistoryCutoff UniversalSinc.fixedScale
      (log X-UniversalSinc.fixedScale)=Nat.floor X := by
    unfold nativeHistoryCutoff
    rw [sub_add_cancel,Real.exp_log hX0]
  rw [hc] at hh
  rw [hh]
  simp only [S, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hnA : firstScale X<(n:ℝ)
  · simp [hnA]
  · have hn0 : 0<(n:ℝ) := by
      exact_mod_cast (show 0<n from (Finset.mem_Icc.mp hn).1)
    have hlog := Real.log_le_log hn0 (le_of_not_gt hnA)
    have hcut : UniversalSinc.fixedScale≤t-log (n:ℝ) := by linarith
    simp [hnA,source_family_zero_at_or_after_right 0 _ hcut]


/-- The order-one local ramp is the exact scaled literal finite ramp,
with the same strict lower cutoff and inclusive upper floor. -/
theorem local_ramp_eq_literal_scaled (X x : ℝ) (hx : 0<x) :
    localRamp 1 X (log x)=
      (∑ n ∈ Finset.Icc 1 (Nat.floor x),
        if firstScale X<(n:ℝ) then ArithmeticFunction.vonMangoldt n*(x/n-1) else 0)
          /sqrt x := by
  have hs : sqrt x=exp (log x/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]
    congr 1 <;> ring
  have he : exp (-log x/2)=1/sqrt x := by
    rw [hs,show -log x/2=-(log x/2) by ring,Real.exp_neg,one_div]
  unfold localRamp
  rw [Real.exp_log hx,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : firstScale X<(n:ℝ)
  · rw [if_pos h,if_pos h]
    have hn0 : 0<n := (Finset.mem_Icc.mp hn).1
    have hnx : (n:ℝ)≤x := (Nat.le_floor_iff' hn0.ne').mp (Finset.mem_Icc.mp hn).2
    have hterm := green_weighted_ramp_term n (log x) hn0
      (by simpa [Real.exp_log hx] using hnx)
    rw [Real.exp_log hx,he] at hterm
    change ArithmeticFunction.vonMangoldt n/sqrt (n:ℝ)*
      causalGreenOne (log x-log n)=_
    rw [hterm]
    ring
  · simp [h]

/-- S5.03d: exact multiplicative-variable form of every order-one
background cost. The Jacobian is 1/x, not a constant-window approximation. -/
theorem local_ramp_quotient_change_variables (X : ℝ) (B : ℝ→ℝ)
    (hX : admissibleX X) (hB : background 1 B) :
    (∫ t in Set.Icc (log (firstScale X)) (log X), |localRamp 1 X t-B t|) =
      ∫ x in Set.Icc (firstScale X) X,
        |(∑ n ∈ Finset.Icc 1 (Nat.floor x),
          if firstScale X<(n:ℝ) then ArithmeticFunction.vonMangoldt n*(x/n-1) else 0)
          -sqrt x*B (log x)|/(sqrt x*x) := by
  let A := firstScale X
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hA0 : 0<A := by dsimp [A]; linarith [hX.2]
  have hT := Real.log_le_log (exp_pos (4:ℝ)) hX.1
  rw [Real.log_exp] at hT
  have hAX : A≤X := by
    dsimp [A,firstScale]
    apply (div_le_iff₀ (by positivity : 0<(log X)^2)).mpr
    have hsq : 1≤(log X)^2 := by nlinarith
    simpa using mul_le_mul_of_nonneg_left hsq hX0.le
  have hlog : log A≤log X := Real.log_le_log hA0 hAX
  have hxpos : ∀ x∈Set.uIcc A X,0<x := by
    intro x hx
    rw [Set.uIcc_of_le hAX] at hx
    exact hA0.trans_le hx.1
  let g : ℝ→ℝ := fun t=>|localRamp 1 X t-B t|
  have hg : ContinuousOn g (log '' Set.uIcc A X) := by
    apply ((local_ramp_continuous_on 1 X le_rfl hX0).sub
      (background_continuous hB).continuousOn).abs.mono
    rintro _ ⟨x,hx,rfl⟩
    have hxp := hxpos x hx
    rw [Set.uIcc_of_le hAX] at hx
    exact Real.log_le_log hxp hx.2
  have hd : ∀ x∈Set.uIcc A X,HasDerivAt log (x⁻¹) x :=
    fun x hx=>Real.hasDerivAt_log (hxpos x hx).ne'
  have hc : ContinuousOn (fun x : ℝ=>x⁻¹) (Set.uIcc A X) := by
    intro x hx
    exact (continuousAt_inv₀ (hxpos x hx).ne').continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv' hd hc hg
  change (∫ t in Set.Icc (log A) (log X),g t)=_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlog]
  rw [← hsub]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hAX]
  apply intervalIntegral.integral_congr
  intro x hx
  have hp := hxpos x hx
  have hs : 0<sqrt x := Real.sqrt_pos.2 hp
  dsimp [Function.comp_def,g]
  rw [local_ramp_eq_literal_scaled X x hp]
  let R : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor x),
    if firstScale X<(n:ℝ) then ArithmeticFunction.vonMangoldt n*(x/n-1) else 0
  change |R/sqrt x-B (log x)| * x⁻¹=|R-sqrt x*B (log x)|/(sqrt x*x)
  have he : R/sqrt x-B (log x)=(R-sqrt x*B (log x))/sqrt x := by
    field_simp [hs.ne']
  rw [he,abs_div,abs_of_nonneg hs.le]
  ring

end Zeta23.Step4Compression.Native.S5
