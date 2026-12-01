import Zeta23.Step4Compression.Native.S5.LocalRamp
import Zeta23.Step4Compression.Native.S5.LocalCost

noncomputable section
open Real Set MeasureTheory Finset
open scoped BigOperators
open Zeta23.CCM Zeta23.OPICAFollowup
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
      ∫ v : ℝ,sourceOrderFamily j v*(localRamp j X (t-v)-B(t-v)) := by
  classical
  let S := (Icc 1 (Nat.floor X)).filter (fun n=>firstScale X<(n:ℝ))
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hA0 : 0<firstScale X := by linarith [hX.2]
  have hfin := finite_green_source_eval j hj S nativePrimeCoefficient t
  have hbi : Integrable (fun v : ℝ=>sourceOrderFamily j v*B(t-v)) :=
    ((sourceFamily_contDiff j).continuous.mul
      ((background_continuous hB).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (sourceFamily_hasCompactSupport j).mul_right
  have he : (fun v : ℝ=>sourceOrderFamily j v*(localRamp j X (t-v)-B(t-v))) =
      fun v : ℝ=>sourceOrderFamily j v*
        (∑ n ∈ S,nativePrimeCoefficient n*green j (t-v-log n))-
        sourceOrderFamily j v*B(t-v) := by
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
  rw [hh,S,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hnA : firstScale X<(n:ℝ)
  · simp [hnA]
  · have hn0 : 0<(n:ℝ) := by
      exact_mod_cast (show 0<n from (Finset.mem_Icc.mp hn).1)
    have hlog := Real.log_le_log hn0 (le_of_not_gt hnA)
    have hcut : UniversalSinc.fixedScale≤t-log (n:ℝ) := by linarith
    simp [hnA,source_family_zero_at_or_after_right 0 _ hcut]

end Zeta23.Step4Compression.Native.S5
