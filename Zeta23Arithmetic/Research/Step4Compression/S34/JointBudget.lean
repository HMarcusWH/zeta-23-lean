import Mathlib

namespace Zeta23Arithmetic.Research.Step4Compression.S34

theorem defect_budget_rewrite (n d k H L δ K J B : ℝ)
    (h : n + k = d) (_hn : 0 < n) :
    (2 * d + n) * L + 2 * δ + J + k * (K - H) ≤ n * B ↔
      k * (B + K - H - L) + 2 * δ + J ≤ d * (B - 3 * L) := by
  subst d
  constructor <;> intro hh <;> nlinarith only [hh]

theorem quotient_joint_budget_rewrite (n d k H L δ Q g B : ℝ)
    (h : n + k = d) (_hn : 0 < n) :
    (2 * d + n) * L + 2 * δ + Q + k * g - k * H ≤ n * B ↔
      k * (B - H - L) + Q + k * g + 2 * δ ≤ d * (B - 3 * L) := by
  subst d
  constructor <;> intro hh <;> nlinarith only [hh]

/-- A rank-deficit upper bound must be multiplied by a nonnegative price. -/
theorem joint_tolerance_overhead_budget (n d k kmax H L δ K J B : ℝ)
    (h : n + k = d) (hn : 0 < n) (hk : 0 ≤ k) (hkk : k ≤ kmax)
    (hcost : kmax * max (B + K - H - L) 0 + 2 * δ + J ≤ d * (B - 3 * L)) :
    (2 * d + n) * L + 2 * δ + J + k * (K - H) ≤ n * B := by
  let A := B + K - H - L
  have hprice : k * A ≤ kmax * max A 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left A 0) hk).trans
      (mul_le_mul_of_nonneg_right hkk (le_max_right A 0))
  apply (defect_budget_rewrite n d k H L δ K J B h hn).2
  dsimp [A] at hprice
  linarith only [hprice, hcost]

end Zeta23Arithmetic.Research.Step4Compression.S34
