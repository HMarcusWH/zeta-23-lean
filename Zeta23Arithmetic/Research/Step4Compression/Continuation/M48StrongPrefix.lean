import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48StrongPrefixData

/-! M48: the strong and exact old costs are paid by one actual prefix.
M47's 104 quartic defect interface is unchanged. Candidate source only. -/
noncomputable section
open Finset Module Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- The weaker historical cardinal budget follows directly from the
strong one; no second choice of translates is required. -/
theorem m48_old_cost_of_strong (b c d cost : ℝ) (hb : 1000 ≤ b)
    (hd : 0 ≤ d) (hc : c ≤ 2*d)
    (hcost : cost ≤ (80/19:ℝ)*d*log b+c) :
    cost ≤ 5*d*log (1+b^2) := by
  have hb0 : 0 < b := by linarith
  have hlog1 : 1 ≤ log b := by
    have he : exp 1 ≤ b := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (exp_pos _) he
  have hlog2 : 2*log b ≤ log (1+b^2) := by
    calc
      _ = log (b^2) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := Real.log_le_log (by positivity) (by linarith)
  have hdlog : d ≤ d*log b := by
    simpa using mul_le_mul_of_nonneg_left hlog1 hd
  have hpaid : (80/19:ℝ)*d*log b+c ≤ 10*d*log b := by
    nlinarith only [hc,hdlog,hd]
  calc
    cost ≤ _ := hcost
    _ ≤ 10*d*log b := hpaid
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hlog2 (show 0≤5*d by positivity)
      nlinarith only [h]

/-- A real rank threshold is preserved, rather than charging an
extra integer unit of defect. -/
theorem m48_old_rank_of_strong (b d n : ℝ) (hb : 1000 ≤ b) (hd : 0 ≤ d)
    (hr : (1-104/b^4)*d ≤ n) : (1-4/b^2)*d ≤ n := by
  have hb0 : 0 < b := by linarith
  have hb2 : (26:ℝ) ≤ b^2 := by
    have hh := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 2
    norm_num at hh
    linarith
  have hsmall : (104:ℝ)/b^4 ≤ 4/b^2 := by
    calc
      _ = (104/b^2)/b^2 := by field_simp [hb0.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mpr (by linarith : (104:ℝ)≤4*b^2)) (by positivity)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) hd).trans hr

variable {P : Parameters}

/-- Forgetting the tags is a projection, never a new choice of y. -/
theorem m48_exact_short_of_prefix (D : Data P) (p : M48StrongPrefix D) : ExactShort D := by
  exact ⟨p.w.basis.n,p.w.basis.y,p.w.basis.row_independent,p.old_rank,
    ⟨_,mul_le_mul_of_nonneg_right p.old_cost (Data.HasLogBound.pos D).le,p.w.index⟩,
    p.w.covolume⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
