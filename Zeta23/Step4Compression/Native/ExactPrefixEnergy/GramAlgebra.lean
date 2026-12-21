import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact algebra for the three source coordinates

These are universal real algebraic identities and a valid overlap receiver.
They do not postulate or prove the arithmetic covariance lower bounds used as
the receiver's explicit premises. No all-scale source conditioning is claimed.
-/

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

theorem coordinate_sos_identity (β u v : ℝ) :
    4 * (β ^ 2 + u ^ 2 + v ^ 2) - ((β - u - v) ^ 2 + u ^ 2 + v ^ 2) =
      β ^ 2 + (β + u) ^ 2 + (β + v) ^ 2 + (u - v) ^ 2 := by
  ring

theorem coordinate_norm_bound (β u v : ℝ) :
    (β - u - v) ^ 2 + u ^ 2 + v ^ 2 ≤ 4 * (β ^ 2 + u ^ 2 + v ^ 2) := by
  have h := coordinate_sos_identity β u v
  nlinarith [sq_nonneg β, sq_nonneg (β + u), sq_nonneg (β + v), sq_nonneg (u - v)]

/-- Correctly combines overlapping lower bounds; no disjointness is assumed. -/
theorem conditioning_lower_of_overlapping_bounds (J a β u v : ℝ)
    (hJ : 0 ≤ J)
    (ht : J / 12288 * (u ^ 2 + v ^ 2) ≤ a)
    (hp : 3 * J / 1024 * β ^ 2 ≤ a) :
    J / 98304 * ((β - u - v) ^ 2 + u ^ 2 + v ^ 2) ≤ a := by
  have hhalf : J / 24576 * (β ^ 2 + u ^ 2 + v ^ 2) ≤ a := by
    nlinarith [mul_nonneg hJ (sq_nonneg β)]
  have hscaled := mul_le_mul_of_nonneg_left (coordinate_norm_bound β u v)
    (show 0 ≤ J / 98304 by positivity)
  nlinarith

end Zeta23.Step4Compression.Native.ExactPrefixEnergy
