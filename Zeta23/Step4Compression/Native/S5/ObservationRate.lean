import Zeta23.Step4Compression.Common.Definitions

noncomputable section
open Filter Real
open scoped Topology
namespace Zeta23.Step4Compression.Native.S5

/-- Squeeze the log rate between the actual norm-first observation
and the subpower-loss upper bound. No existence of a physical
observation satisfying these premises is asserted. -/
theorem log_rate_of_norm_first_observation
    (A E L U : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ᶠ T : ℝ in atTop, 0 ≤ A T ∧ 0 ≤ E T ∧ 0 ≤ L T ∧ 0 ≤ U T ∧
      E T ≤ L T * (A T)^2 ∧ A T ≤ exp (a*T)*U T)
    (hL : Tendsto (fun T => log (1+L T)/T) atTop (𝓝 0))
    (hU : Tendsto (fun T => log (1+U T)/T) atTop (𝓝 0))
    (hE : Tendsto (fun T => log (1+E T)/(2*T)) atTop (𝓝 a)) :
    Tendsto (fun T => log (1+A T)/T) atTop (𝓝 a) := by
  have hb : ∀ᶠ T : ℝ in atTop,
      log (1+E T)/(2*T) - (log (1+L T)/T)/2 ≤ log (1+A T)/T ∧
      log (1+A T)/T ≤ a + log (1+U T)/T := by
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with T ht hT
    obtain ⟨hA,hE₀,hL₀,hU₀,hobs,hup⟩ := ht
    have hposA : 0 < 1+A T := by linarith
    have hposE : 0 < 1+E T := by linarith
    have hposL : 0 < 1+L T := by linarith
    have hposU : 0 < 1+U T := by linarith
    have hl : 1+E T ≤ (1+L T)*(1+A T)^2 := by
      nlinarith only [hobs,hA,hL₀,sq_nonneg (A T),
        mul_nonneg hL₀ hA]
    have hl' := Real.log_le_log hposE hl
    rw [Real.log_mul hposL.ne' (pow_ne_zero _ hposA.ne'),Real.log_pow] at hl'
    have hExp : 1 ≤ exp (a*T) := Real.one_le_exp_iff.mpr (mul_nonneg ha hT.le)
    have hu : 1+A T ≤ exp (a*T)*(1+U T) := by
      linarith only [hup,hExp]
    have hu' := Real.log_le_log hposA hu
    rw [Real.log_mul (Real.exp_ne_zero _) hposU.ne',Real.log_exp] at hu'
    constructor
    · have hdiv := div_le_div_of_nonneg_right hl' (show 0≤2*T by positivity)
      calc
        log (1+E T)/(2*T)-(log (1+L T)/T)/2 ≤
            (log (1+L T)+2*log (1+A T))/(2*T)-(log (1+L T)/T)/2 := by
              exact sub_le_sub_right (by simpa using hdiv) _
        _ = log (1+A T)/T := by field_simp [hT.ne'] <;> ring
    · calc
        log (1+A T)/T ≤ (a*T+log (1+U T))/T :=
          div_le_div_of_nonneg_right hu' hT.le
        _ = a+log (1+U T)/T := by field_simp [hT.ne'] <;> ring
  have hlow : Tendsto (fun T => log (1+E T)/(2*T)-(log (1+L T)/T)/2)
      atTop (𝓝 a) := by
    simpa using hE.sub (hL.div_const (2:ℝ))
  have hhigh : Tendsto (fun T => a+log (1+U T)/T) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add hU
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hb.mono fun _ hh => hh.1) (hb.mono fun _ hh => hh.2)

end Zeta23.Step4Compression.Native.S5
