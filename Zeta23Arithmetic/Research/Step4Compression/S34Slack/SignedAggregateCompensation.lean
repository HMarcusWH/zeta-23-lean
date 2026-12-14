import Zeta23Arithmetic.Research.Step4Compression.S34Slack.ActualClearanceObstruction
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightScale

/-!
R3-05: bounded signed compensation on one actual selected-prefix completion.
The Round 2 obstruction allowed only nonnegative extra allocations. Here the
actual negative term -k*mainHeight is bounded from the original selected
near-spanning inequality, the fixed completion's dimension equation, and the
retained main-height estimate. Its compensation cannot rescue uniform pricing.

This applies to the selected-prefix/fixed-M49-completion branch. An arbitrary
RelaxedAggregateReceipt need not expose those data, so no universal obstruction
to the supplier is asserted. A lower bound on the optimal index is not asserted.
The height estimate and arithmetic input retain Alpöge / Claude / Anthropic
attribution, lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. All candidate bodies remain unqualified until exact replay.
-/
noncomputable section
open Real Filter Parameters
open Zeta23.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

/-- The full actual non-index part may be negative, but its negative part
is bounded on the same selected family and same fixed completion. No sign
condition on mainHeight, V or δ is added. -/
theorem selected_signed_overhead_lower {P : Parameters}
    (D : Data P) (w : M48SelectedPrefix D) {V δ : ℝ}
    (z : M49FixedCompletion D w.n w.y V δ) :
    -(7 / 3 : ℝ) * (w.n : ℝ) * (D.logB * D.budget) ≤
      (2 * (D.rowDim : ℝ) + (w.n : ℝ)) * (D.logB * D.budget) +
        m49Q D z.k + (z.k : ℝ) * m49G D - (z.k : ℝ) * D.mainHeight := by
  have hb : (1000 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb0 : 0 < D.b := by linarith only [hb]
  have hb2 : (16 : ℝ) ≤ D.b ^ 2 := by
    have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1000 by norm_num) hb 2
    norm_num at hs
    linarith only [hs]
  have hdim : (w.n : ℝ) + (z.k : ℝ) = D.rowDim := by
    exact_mod_cast z.dim_eq.symm
  have hk' : (z.k : ℝ) ≤ 4 / D.b ^ 2 * (D.rowDim : ℝ) := by
    nlinarith only [w.near, hdim]
  have hk : (z.k : ℝ) * D.b ^ 2 ≤ 4 * D.rowDim := by
    have hs := mul_le_mul_of_nonneg_right hk' (sq_nonneg D.b)
    have he : (4 / D.b ^ 2 * (D.rowDim : ℝ)) * D.b ^ 2 = 4 * D.rowDim := by
      field_simp [hb0.ne'] <;> ring
    rwa [he] at hs
  have hkdim : (z.k : ℝ) ≤ (D.rowDim : ℝ) / 4 := by
    have hs := mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg z.k)
    nlinarith only [hs, hk]
  have hn : (3 / 4 : ℝ) * (D.rowDim : ℝ) ≤ (w.n : ℝ) := by
    linarith only [hkdim, hdim]
  have hk3 : (z.k : ℝ) * D.b ^ 3 ≤ 4 * (D.rowDim : ℝ) * D.b := by
    have hs := mul_le_mul_of_nonneg_right hk hb0.le
    nlinarith only [hs]
  have hL : D.b ≤ D.logB * D.budget := D.le_of_hasLogBound
  have hL0 : 0 ≤ D.logB * D.budget := hb0.le.trans hL
  have hH := mul_le_mul_of_nonneg_left
    ((le_abs_self D.mainHeight).trans (m49_raw_main_height_abs P D))
    (Nat.cast_nonneg z.k)
  have hbL := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ 4 * (D.rowDim : ℝ) by positivity)
  have hcomp : 0 ≤ m49Q D z.k + (z.k : ℝ) * m49G D := by
    have hx : 0 < D.x := Real.exp_pos _
    have hx1 : 0 < D.x₁ := Real.exp_pos _
    dsimp [m49Q, m49Beta, m49G]
    positivity
  have hnL := mul_le_mul_of_nonneg_right hn hL0
  have hnL0 : 0 ≤ (w.n : ℝ) * (D.logB * D.budget) :=
    mul_nonneg (Nat.cast_nonneg _) hL0
  nlinarith only [hH, hk3, hbL, hcomp, hnL, hnL0]

/-- A literal full signed budget forces a small number of uniformly priced
pivots even after the actual negative completion term is permitted.
The hypothesis on J identifies this particular pricing construction. -/
theorem served_signed_pivot_budget_bound
    (D : Data m48ServedParameters) (w : M48SelectedPrefix D) {V δ : ℝ}
    (z : M49FixedCompletion D w.n w.y V δ) (J S : ℝ) (r : ℕ)
    (hS : 1 ≤ S)
    (hprice : (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) *
      Real.log (535919 : ℝ) ≤ J)
    (hbudget : (2 * (D.rowDim : ℝ) + (w.n : ℝ)) * (D.logB * D.budget) + J +
      m49Q D z.k + (z.k : ℝ) * m49G D - (z.k : ℝ) * D.mainHeight ≤
        (w.n : ℝ) * (D.logB ^ 2 * D.budget * S)) :
    (D.m : ℝ) * (r : ℝ) ≤
      4 * (18480 * 535919 : ℝ) * (w.n : ℝ) * D.logB ^ 5 * S := by
  have hell : (64 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hell0 : 0 ≤ D.logB := by linarith only [hell]
  have hB : 0 < D.budget := Data.HasLogBound.pos D
  have hL0 : 0 ≤ D.logB * D.budget := by positivity
  have hbase0 := mul_le_mul_of_nonneg_right
    (show (7 / 3 : ℝ) ≤ D.logB by linarith only [hell]) hL0
  have hscale := le_mul_of_one_le_right
    (show 0 ≤ D.logB ^ 2 * D.budget by positivity) hS
  have hbase : (7 / 3 : ℝ) * (D.logB * D.budget) ≤
      D.logB ^ 2 * D.budget * S := by
    nlinarith only [hbase0, hscale]
  have hbaseN := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg w.n)
  have hover := selected_signed_overhead_lower D w z
  have hcost : (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) *
      Real.log (535919 : ℝ) ≤ (w.n : ℝ) * (D.logB ^ 2 * D.budget * (2 * S)) := by
    nlinarith only [hprice, hbudget, hover, hbaseN]
  have h := served_uniform_pivot_budget_bound D (2 * S) w.n r hcost
  nlinarith only [h]

/-- On the original M50 scale, actual signed compensation changes the
constant, but not the vanishing affordable fraction. -/
theorem served_signed_pivot_density_at_scale
    (D : Data m48ServedParameters) (w : M48SelectedPrefix D) {V δ : ℝ}
    (z : M49FixedCompletion D w.n w.y V δ) (ε σ J : ℝ) (r : ℕ)
    (hσ : 0 ≤ σ) (hlog : D.logB = D.x ^ ε)
    (hprice : (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) *
      Real.log (535919 : ℝ) ≤ J)
    (hbudget : (2 * (D.rowDim : ℝ) + (w.n : ℝ)) * (D.logB * D.budget) + J +
      m49Q D z.k + (z.k : ℝ) * m49G D - (z.k : ℝ) * D.mainHeight ≤
        (w.n : ℝ) * (D.logB ^ 2 * D.budget * D.x ^ σ)) :
    (r : ℝ) ≤
      4 * (18480 * 535919 : ℝ) * (w.n : ℝ) * D.x ^ (5 * ε + σ - 1 / 2) := by
  have hx : 0 < D.x := Real.exp_pos _
  have hx1 : 1 ≤ D.x := D.le_of_hasLogBound
  have hS : 1 ≤ D.x ^ σ := Real.one_le_rpow hx1 hσ
  have hmHalf : D.x ^ (1 / 2 : ℝ) ≤ (D.m : ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    change exp (log (exp D.logX) * (1 / 2 : ℝ)) ≤ (D.m : ℝ)
    rw [Real.log_exp, show D.logX * (1 / 2 : ℝ) = D.logX / 2 by ring]
    exact D.m_mem.1
  have hpow : D.logB ^ 5 * D.x ^ σ = D.x ^ (5 * ε + σ) := by
    rw [hlog, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1 <;> ring
  have hbound := (mul_le_mul_of_nonneg_right hmHalf (Nat.cast_nonneg r)).trans
    (served_signed_pivot_budget_bound D w z J (D.x ^ σ) r hS hprice hbudget)
  have hbound' : (r : ℝ) * D.x ^ (1 / 2 : ℝ) ≤
      4 * (18480 * 535919 : ℝ) * (w.n : ℝ) * D.x ^ (5 * ε + σ) := by
    calc
      (r : ℝ) * D.x ^ (1 / 2 : ℝ) = D.x ^ (1 / 2 : ℝ) * (r : ℝ) := mul_comm _ _
      _ ≤ 4 * (18480 * 535919 : ℝ) * (w.n : ℝ) * D.logB ^ 5 * D.x ^ σ := hbound
      _ = 4 * (18480 * 535919 : ℝ) * (w.n : ℝ) * D.x ^ (5 * ε + σ) := by
        rw [← hpow]
        ring
  calc
    (r : ℝ) ≤ (4 * (18480 * 535919 : ℝ) * (w.n : ℝ) *
        D.x ^ (5 * ε + σ)) / D.x ^ (1 / 2 : ℝ) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr hbound'
    _ = 4 * (18480 * 535919 : ℝ) * (w.n : ℝ) *
        D.x ^ (5 * ε + σ - 1 / 2) := by
      rw [Real.rpow_sub hx]
      ring

/-- The actual selected-prefix/fixed-completion branch cannot eventually
pay uniform clearing on every row through its literal full signed budget.
This quantifies over each admissible rebase and leaves cheaper physical
prices and other compatible completions outside the obstruction. -/
theorem eventual_no_selected_uniform_signed_aggregate (η ε σ : ℝ)
    (hε : 0 < ε) (_hε1 : ε < 1 / 100) (hσ : 0 ≤ σ)
    (hη : η ≤ 1 / 2) (hgap : 6 * ε + σ < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : Data m48ServedParameters),
      D.x = x → D.logB = x ^ ε → ∀ (u : ℝ) (hv : ValidRebase D u)
      (w : M48SelectedPrefix (rebase D u hv)) {V δ : ℝ}
      (z : M49FixedCompletion (rebase D u hv) w.n w.y V δ) (J : ℝ),
      0 < w.n →
      (w.n : ℝ) * ((rebase D u hv).m48ProjectedClearance 535919 : ℝ) *
        Real.log (535919 : ℝ) ≤ J →
      ¬ ((2 * ((rebase D u hv).rowDim : ℝ) + (w.n : ℝ)) *
            ((rebase D u hv).logB * (rebase D u hv).budget) + J +
          m49Q (rebase D u hv) z.k + (z.k : ℝ) * m49G (rebase D u hv) -
            (z.k : ℝ) * (rebase D u hv).mainHeight ≤
          (w.n : ℝ) * ((rebase D u hv).logB ^ 2 * (rebase D u hv).budget * x ^ σ)) := by
  have hgap' : 5 * ε + σ < 1 / 2 := by linarith only [hε, hη, hgap]
  obtain ⟨X, hX⟩ := eventual_strict_power_gap (1 / 2) (5 * ε + σ)
    (4 * (18480 * 535919 : ℝ)) hgap'
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro D hDx hlog u hv w V δ z J hn hprice hbudget
  let D' := rebase D u hv
  have hDx' : D'.x = x := hDx
  have hlog' : D'.logB = x ^ ε := hlog
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hS : 1 ≤ x ^ σ := Real.one_le_rpow hx1 hσ
  have hpaid := served_signed_pivot_budget_bound D' w z J (x ^ σ) w.n hS hprice hbudget
  have hpow : D'.logB ^ 5 * x ^ σ = x ^ (5 * ε + σ) := by
    rw [hlog', ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
    congr 1 <;> ring
  have hmHalf : x ^ (1 / 2 : ℝ) ≤ (D'.m : ℝ) := by
    rw [← hDx', Real.rpow_def_of_pos (Real.exp_pos D'.logX)]
    change exp (log (exp D'.logX) * (1 / 2 : ℝ)) ≤ (D'.m : ℝ)
    rw [Real.log_exp, show D'.logX * (1 / 2 : ℝ) = D'.logX / 2 by ring]
    exact D'.m_mem.1
  have hn' : 0 < (w.n : ℝ) := Nat.cast_pos.mpr hn
  have hstrict := mul_lt_mul_of_pos_right (hX x hx) hn'
  have hlower := mul_le_mul_of_nonneg_right hmHalf hn'.le
  have hpaid' : (D'.m : ℝ) * (w.n : ℝ) ≤
      (4 * (18480 * 535919 : ℝ)) * x ^ (5 * ε + σ) * (w.n : ℝ) := by
    calc
      (D'.m : ℝ) * (w.n : ℝ) ≤
          4 * (18480 * 535919 : ℝ) * (w.n : ℝ) * D'.logB ^ 5 * x ^ σ := hpaid
      _ = (4 * (18480 * 535919 : ℝ)) * x ^ (5 * ε + σ) * (w.n : ℝ) := by
        rw [← hpow]
        ring
  linarith only [hstrict, hlower, hpaid']

end Zeta23Arithmetic.Research.Step4Compression.S34Slack
