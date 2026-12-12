import Mathlib

namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

theorem remainder_bound_of_power_slack_budget (n mr J B x σ : ℝ)
    (hn : 0 < n) (_hx : 1 ≤ x) (_hσ : 0 ≤ σ)
    (h : n * mr ≤ J) (hJ : J ≤ n * (B * x ^ σ)) :
    mr ≤ B * x ^ σ := by
  by_contra! hbad
  have hp := mul_pos hn (sub_pos.mpr hbad)
  nlinarith only [h.trans hJ, hp]

end Zeta23Arithmetic.Research.Step4Compression.S34Slack
