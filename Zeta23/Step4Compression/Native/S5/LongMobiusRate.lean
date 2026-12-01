import Zeta23.Step4Compression.Common.Definitions

namespace Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Common Filter
open scoped Topology

theorem log_rate_stable_subpower_error (d e ε : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hε : 0 ≤ ε) (h : |d - e| ≤ ε) :
    |Real.log (1 + d) - Real.log (1 + e)| ≤ Real.log (1 + ε) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hd' : 0 < 1 + d := by linarith
  have he' : 0 < 1 + e := by linarith
  have hε' : 0 < 1 + ε := by linarith
  have h₁ : 1 + d ≤ (1 + e) * (1 + ε) := by nlinarith [mul_nonneg he hε]
  have h₂ : 1 + e ≤ (1 + d) * (1 + ε) := by nlinarith [mul_nonneg hd hε]
  have a := Real.log_le_log hd' h₁
  have b := Real.log_le_log he' h₂
  rw [Real.log_mul (ne_of_gt he') (ne_of_gt hε')] at a
  rw [Real.log_mul (ne_of_gt hd') (ne_of_gt hε')] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Genuine full-limit stability, conditional on the actual subpower error
and original rate. This is not a proof of either asymptotic premise. -/
theorem log_rate_stable_subpower_error_limit (D D' E : ℝ → ℝ) (a : ℝ)
    (h : ∀ᶠ T in atTop, 0 ≤ D T ∧ 0 ≤ D' T ∧ 0 ≤ E T ∧ |D T - D' T| ≤ E T)
    (hD : Tendsto (logRate D) atTop (𝓝 a))
    (hE : Tendsto (logRate E) atTop (𝓝 0)) :
    Tendsto (logRate D') atTop (𝓝 a) := by
  have hb : ∀ᶠ T : ℝ in atTop,
      logRate D T - logRate E T ≤ logRate D' T ∧
      logRate D' T ≤ logRate D T + logRate E T := by
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with T ht hT
    obtain ⟨hd, hd', he, hh⟩ := ht
    obtain ⟨hl, hu⟩ := abs_le.mp (log_rate_stable_subpower_error (D T) (D' T) (E T) hd hd' he hh)
    have hlow : (Real.log (1 + D T) - Real.log (1 + E T)) / T ≤
        Real.log (1 + D' T) / T :=
      div_le_div_of_nonneg_right (by linarith only [hu]) hT.le
    have hhigh : Real.log (1 + D' T) / T ≤
        (Real.log (1 + D T) + Real.log (1 + E T)) / T :=
      div_le_div_of_nonneg_right (by linarith only [hl]) hT.le
    simpa only [logRate, sub_div, add_div] using And.intro hlow hhigh
  have hlow : Tendsto (fun T => logRate D T - logRate E T) atTop (𝓝 a) := by
    simpa using hD.sub hE
  have hhigh : Tendsto (fun T => logRate D T + logRate E T) atTop (𝓝 a) := by
    simpa using hD.add hE
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hb.mono fun _ ht => ht.1) (hb.mono fun _ ht => ht.2)

end Zeta23.Step4Compression.Native.S5
