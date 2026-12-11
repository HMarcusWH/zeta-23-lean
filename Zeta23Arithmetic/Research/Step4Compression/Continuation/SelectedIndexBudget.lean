import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The old near-spanning and total index bounds already buy the original
S4.06 budget. A stronger quartic defect bound is unnecessary here. -/
theorem selected_index_eighth_budget (b ell d n k L H δ : ℝ)
    (hb : 1000 ≤ b) (hell : 64 ≤ ell) (hd : 0 < d) (hk0 : 0 ≤ k)
    (hL : b ≤ L) (hdim : n + k = d) (hnear : (1 - 4 / b ^ 2) * d ≤ n)
    (hH : |H| ≤ b ^ 3) (hδ : δ ≤ 15 * d * L) :
    0 < n ∧ (2 * d + n) * L + 2 * δ + k * (b ^ 3 / 8 - H) ≤ n * (ell * L) := by
  have hb0 : 0 < b := by linarith
  have hL0 : 0 ≤ L := hb0.le.trans hL
  have hb2 : (256 : ℝ) ≤ b ^ 2 :=
    (by norm_num : (256 : ℝ) ≤ 1000 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hb 2)
  have he : 4 / b ^ 2 ≤ (1 / 64 : ℝ) :=
    (div_le_iff₀ (by positivity)).2 (by linarith only [hb2])
  have hn : (63 / 64 : ℝ) * d ≤ n := by
    have h := mul_le_mul_of_nonneg_right he hd.le
    nlinarith only [h, hnear]
  have hn0 : 0 < n := by linarith only [hn, hd]
  have hnd : n ≤ d := by linarith only [hdim, hk0]
  have hk : k ≤ 4 / b ^ 2 * d := by nlinarith only [hnear, hdim]
  have hk2 : k * b ^ 2 ≤ 4 * d := calc
    _ ≤ (4 / b ^ 2 * d) * b ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg b)
    _ = _ := by field_simp [hb0.ne'] <;> ring
  have hHneg : -H ≤ b ^ 3 := (neg_le_abs H).trans hH
  have hdefect : k * (b ^ 3 / 8 - H) ≤ (9 / 2 : ℝ) * d * L := calc
    _ ≤ k * ((9 / 8 : ℝ) * b ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith only [hHneg]) hk0
    _ = (9 / 8 : ℝ) * (k * b ^ 2) * b := by ring
    _ ≤ (9 / 8 : ℝ) * (4 * d) * b := by gcongr
    _ = (9 / 2 : ℝ) * d * b := by ring
    _ ≤ _ := by gcongr
  have hbase : (2 * d + n) * L ≤ 3 * d * L :=
    mul_le_mul_of_nonneg_right (by linarith only [hnd]) hL0
  have hrank := mul_le_mul_of_nonneg_right hn hL0
  have hscale := mul_le_mul_of_nonneg_right hell (mul_nonneg hn0.le hL0)
  have hdL : 0 ≤ d * L := mul_nonneg hd.le hL0
  refine ⟨hn0, ?_⟩
  nlinarith only [hbase, hδ, hdefect, hrank, hscale, hdL]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
