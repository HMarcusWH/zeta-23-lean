import Zeta23.Step4Compression.Native.S5.Targets
import Zeta23.Step4Compression.Native.S5.GreenKernel

noncomputable section
open Set MeasureTheory Real
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5
namespace Zeta23.Step4Compression.Native.S5Prefix

private theorem next_green_continuous (n : ℕ) (hc : Continuous (green (n+1))) :
    Continuous (green (n+2)) := by
  let f : ℝ → ℝ → ℝ := fun s u => causalGreenOne (s-s*u)*green (n+1) (s*u)
  have hfc : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × ℝ =>
      causalGreenOne (p.1-p.1*p.2)*green (n+1) (p.1*p.2))
    exact (causal_green_one_continuous.comp
      (continuous_fst.sub (continuous_fst.mul continuous_snd))).mul
      (hc.comp (continuous_fst.mul continuous_snd))
  have hci : Continuous (fun s => ∫ u in Icc (0:ℝ) 1, f s u) :=
    continuous_parametric_integral_of_continuous hfc isCompact_Icc
  have heq : green (n+2) =
      fun s => max s 0 * (∫ u in Icc (0:ℝ) 1, f s u) := by
    funext s
    by_cases hs : 0 ≤ s
    · simp only [green,if_pos hs,max_eq_left hs]
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
      have h := intervalIntegral.smul_integral_comp_mul_left
        (fun u : ℝ => causalGreenOne (s-u)*green (n+1) u)
        (a:=0) (b:=1) s
      simpa [f,smul_eq_mul] using h.symm
    · simp [green,hs,max_eq_right (le_of_not_ge hs)]
  rw [heq]
  exact (continuous_id.max continuous_const).mul hci

private theorem next_green_nonneg (n : ℕ)
    (hn : ∀ s : ℝ, 0 ≤ green (n+1) s) (s : ℝ) :
    0 ≤ green (n+2) s := by
  by_cases hs : 0 ≤ s
  · simp only [green,if_pos hs]
    exact intervalIntegral.integral_nonneg_of_forall hs
      (fun u => mul_nonneg (causal_green_one_nonneg _) (hn u))
  · simp [green,hs]

/-- Every finite causal power is continuous, nonnegative, vanishes at zero,
and is monotone. The induction only uses finite interval integrals. -/
theorem causal_green_nonneg_monotone (j : ℕ) (hj : 1 ≤ j) :
    Continuous (green j) ∧ green j 0=0 ∧
    (∀ s : ℝ, 0 ≤ green j s) ∧ Monotone (green j) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j=n+1 := ⟨j-1,by omega⟩
  induction n with
  | zero =>
    exact ⟨causal_green_one_continuous,causal_green_one_at_zero,
      causal_green_one_nonneg,causal_green_one_mono⟩
  | succ n ih =>
    obtain ⟨hc,hz,hn,hm⟩ := ih (by omega)
    refine ⟨next_green_continuous n hc,by simp [green],
      next_green_nonneg n hn,?_⟩
    intro s t hst
    change green (n+2) s ≤ green (n+2) t
    by_cases hs : 0 ≤ s
    · have ht : 0 ≤ t := hs.trans hst
      let F (v : ℝ) (u : ℝ) := causalGreenOne (v-u)*green (n+1) u
      have hF (v : ℝ) : Continuous (F v) :=
        (causal_green_one_continuous.comp (continuous_const.sub continuous_id)).mul hc
      have hmono : (∫ u in 0..s, F s u) ≤ ∫ u in 0..s, F t u := by
        apply intervalIntegral.integral_mono_on hs ((hF s).intervalIntegrable _ _)
          ((hF t).intervalIntegrable _ _)
        intro u hu
        exact mul_le_mul_of_nonneg_right
          (causal_green_one_mono (sub_le_sub_right hst u)) (hn u)
      have hpos : 0 ≤ ∫ u in s..t, F t u :=
        intervalIntegral.integral_nonneg_of_forall hst
          (fun u => mul_nonneg (causal_green_one_nonneg _) (hn u))
      have h0s : IntervalIntegrable (F t) volume 0 s := (hF t).intervalIntegrable 0 s
      have hstI : IntervalIntegrable (F t) volume s t := (hF t).intervalIntegrable s t
      have hadd := intervalIntegral.integral_add_adjacent_intervals h0s hstI
      simp only [green,if_pos hs,if_pos ht]
      change (∫ u in 0..s,F s u) ≤ ∫ u in 0..t,F t u
      linarith only [hmono,hpos,hadd]
    · have hzs : green (n+2) s = 0 := by simp [green,hs]
      rw [hzs]
      exact next_green_nonneg n hn t

end Zeta23.Step4Compression.Native.S5Prefix
