import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar aggregate budget for the original quadratic near-spanning defect.
No arithmetic datum or selected-index supplier is asserted here. Candidate
proof body, not yet compiled. The coarse constant is deliberately below
the available coefficient 64; no optimality claim is made.
-/

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus

theorem selected_near_aggregate_budget
    (b ell d n k B L H δ C : ℝ)
    (hb : 4 ≤ b) (hd : 0 ≤ d) (hk0 : 0 ≤ k) (hell : 64 ≤ ell)
    (hL : b ≤ L) (hLB : L = ell * B) (hdim : n + k = d)
    (hk : k * b ^ 2 ≤ 4 * d) (hδ : δ ≤ 15 * d * L)
    (hH : |H| ≤ b ^ 3) (hC : C ≤ k * b ^ 3 / 8) :
    (2 * d + n) * L + 2 * δ + C - k * H ≤ n * (ell ^ 2 * B) := by
  have hb0 : 0 ≤ b := by linarith only [hb]
  have hL0 : 0 ≤ L := hb0.trans hL
  have hb2 : (16 : ℝ) ≤ b ^ 2 := by
    have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 by norm_num) hb 2
    norm_num at hs
    exact hs
  have hkdim : k ≤ d / 4 := by
    have hs := mul_le_mul_of_nonneg_left hb2 hk0
    nlinarith only [hs, hk]
  have hn : (3 / 4 : ℝ) * d ≤ n := by linarith only [hkdim, hdim]
  have hn0 : 0 ≤ n := (mul_nonneg (by norm_num) hd).trans hn
  have hnd : n ≤ d := by linarith only [hk0, hdim]
  have hk3 : k * b ^ 3 ≤ 4 * d * b := by
    have hs := mul_le_mul_of_nonneg_right hk hb0
    nlinarith only [hs]
  have hbL := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * d by positivity)
  have hneg := mul_le_mul_of_nonneg_left ((neg_le_abs H).trans hH) hk0
  have hcost : C - k * H ≤ (9 / 2 : ℝ) * d * L := by
    nlinarith only [hC, hneg, hk3, hbL]
  have hndL := mul_le_mul_of_nonneg_right hnd hL0
  have hleft :
      (2 * d + n) * L + 2 * δ + C - k * H ≤ (75 / 2 : ℝ) * d * L := by
    nlinarith only [hδ, hcost, hndL]
  have hnL := mul_le_mul_of_nonneg_right hn hL0
  have h64 := mul_le_mul_of_nonneg_right hell (mul_nonneg hn0 hL0)
  have hright : 48 * d * L ≤ ell * (n * L) := by
    nlinarith only [hnL, h64]
  have heq : n * (ell ^ 2 * B) = ell * (n * L) := by
    rw [hLB]
    ring
  rw [heq]
  have hdL : 0 ≤ d * L := mul_nonneg hd hL0
  nlinarith only [hleft, hright, hdL]

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
