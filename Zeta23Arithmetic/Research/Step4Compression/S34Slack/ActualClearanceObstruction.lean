import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RebaseDefinitions
import Zeta23.Step4Compression.Common.RateLemmas

/-!
Actual-data obstruction to paying the displayed uniform clearing matrix
with the relaxed M50 allowance. The source collision estimate, arithmetic
data and admissible rebase retain Alpöge / Claude / Anthropic attribution,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.

These are bounds on the cost of the particular exponent
`D.m48ProjectedClearance 535919`, not lower bounds on the optimal index.
No existence of a relaxed receipt, short-form supplier or RH is used.
-/
noncomputable section
open Real Filter Finset Parameters
open Zeta23.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

/-- Retain the actual m scale in the served-prime clearance bound. The
earlier logB^41 obstruction follows after discarding this scale information. -/
theorem served_clearance_scaled_lower (D : Data m48ServedParameters) :
    (D.m : ℝ) * D.budget ≤
      (18480 * 535919 : ℝ) * D.logB ^ 3 *
        ((D.m48ProjectedClearance 535919 : ℝ) + D.budget) := by
  have hp := (m48_served_example D).1
  haveI : Fact (Nat.Prime 535919) := ⟨(Finset.mem_filter.mp hp).2.1⟩
  have hL : 0 ≤ D.loss 535919 := (by positivity : 0 ≤
    D.f * D.logB ^ 2 * (D.a / (535919 : ℝ))).trans (D.le_loss 535919)
  have hlog : 1 ≤ Real.log (535919 : ℝ) :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr
      (Real.exp_one_lt_three.le.trans (by norm_num))
  have hallowed := D.sum_allowedLoss_mul_log_le {535919}
  simp only [Finset.sum_singleton] at hallowed
  rw [Data.allowedLoss, if_pos hp] at hallowed
  have h3 : 3 * D.loss 535919 ≤ D.budget :=
    (le_mul_of_one_le_right (show 0 ≤ 3 * D.loss 535919 by positivity) hlog).trans hallowed
  have h2 : 2 * D.loss 535919 ≤ D.budget := by linarith only [hL, h3]
  have he : (D.hybridScaleExponent 535919 : ℝ) + (D.m48ProjectedClearance 535919 : ℝ) =
      (D.unmarkedScaleExponent 535919 : ℝ) := by
    exact_mod_cast D.hybrid_add_projected_clearance hp
  have hfloor : (D.hybridScaleExponent 535919 : ℝ) ≤
      3 * D.loss 535919 - D.gain 535919 := by
    have hr : (D.hybridScaleExponent 535919 : ℝ) ≤ (D.retainedScaleExponent 535919 : ℝ) := by
      exact_mod_cast D.hybridScaleExponent_le 535919
    exact hr.trans (by simpa only [Data.retainedScaleExponent, Data.allowedLoss, if_pos hp] using
      (Int.floor_le (3 * D.loss 535919 - D.gain 535919)))
  have hceil := Int.le_ceil
    ((D.m : ℝ) * D.collisionSum 535919 ∅ + D.loss 535919 - D.gain 535919)
  change _ ≤ (D.unmarkedScaleExponent 535919 : ℝ) at hceil
  have hcover : (D.m : ℝ) * D.collisionSum 535919 ∅ ≤
      (D.m48ProjectedClearance 535919 : ℝ) + D.budget := by
    linarith only [he, hfloor, hceil, h2]
  have htop : D.tops.card = towerDeg D.s := by simp [Data.tops, card_placeClass_eq]
  have hf : (D.f : ℝ) ≤ (D.tops.card : ℝ) * 18480 := by
    rw [htop]
    change ((numInfPlaces (m48ServedParameters.E D.s) : ℕ) : ℝ) ≤ _
    rw [card_infinitePlace_E, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le 18480) (by positivity)
  have hfirst := D.collisionSum_ge_first_top_term (m48_served_order D)
  have hfirst' : (D.tops.card : ℝ) * D.a ≤
      (535919 : ℝ) * D.collisionSum 535919 ∅ := by
    linarith only [hfirst]
  have hscaled := mul_le_mul_of_nonneg_left hfirst'
    (show 0 ≤ (D.m : ℝ) * (18480 : ℝ) * D.logB ^ 3 by
      have : 0 < D.logB := Data.HasLogBound.pos D
      positivity)
  have hell : 0 < D.logB := Data.HasLogBound.pos D
  calc
    (D.m : ℝ) * D.budget = ((D.m : ℝ) * D.logB ^ 3) * ((D.f : ℝ) * D.a) := by
      unfold Data.budget
      ring
    _ ≤ ((D.m : ℝ) * D.logB ^ 3) * (((D.tops.card : ℝ) * 18480) * D.a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)
    _ ≤ (18480 * 535919 : ℝ) * D.logB ^ 3 * ((D.m : ℝ) * D.collisionSum 535919 ∅) := by
      nlinarith only [hscaled]
    _ ≤ (18480 * 535919 : ℝ) * D.logB ^ 3 *
        ((D.m48ProjectedClearance 535919 : ℝ) + D.budget) :=
      mul_le_mul_of_nonneg_left hcover (by positivity)

/-- A finite actual-data comparison, retaining the positive budget and the
source logarithmic scale. No selected family or cost is manufactured. -/
theorem served_clearance_over_power_allowance (D : Data m48ServedParameters) (S : ℝ)
    (hS : 1 ≤ S)
    (hcut : 2 * (18480 * 535919 : ℝ) * D.logB ^ 5 * S < (D.m : ℝ)) :
    D.logB ^ 2 * D.budget * S < (D.m48ProjectedClearance 535919 : ℝ) := by
  have hB : 0 < D.budget := Data.HasLogBound.pos D
  have hell : 1 ≤ D.logB := D.le_of_hasLogBound
  have hpow : 1 ≤ D.logB ^ 2 := by
    nlinarith only [hell, sq_nonneg (D.logB - 1)]
  have hpowS : 1 ≤ D.logB ^ 2 * S :=
    hpow.trans (le_mul_of_one_le_right (sq_nonneg D.logB) hS)
  have hBbound : D.budget ≤ D.logB ^ 2 * D.budget * S := by
    have h := mul_le_mul_of_nonneg_right hpowS hB.le
    nlinarith only [h]
  by_contra! hbad
  have hsum : (D.m48ProjectedClearance 535919 : ℝ) + D.budget ≤
      2 * (D.logB ^ 2 * D.budget * S) := by
    linarith only [hbad, hBbound]
  have hupper := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ (18480 * 535919 : ℝ) * D.logB ^ 3 by positivity)
  have hstrict := mul_lt_mul_of_pos_right hcut hB
  have hlower := served_clearance_scaled_lower D
  nlinarith only [hlower, hupper, hstrict]

/-- The first-scale exponent is fixed before the horizon and before the
arithmetic datum. At every sufficiently late actual M50 scale, the uniform
clearing exponent alone exceeds the entire per-row relaxed allowance. -/
theorem eventual_served_clearance_over_power_allowance (ε σ : ℝ)
    (_hε : 0 < ε) (hσ : 0 ≤ σ) (hgap : 5 * ε + σ < 1 / 2) :
    ∀ᶠ x : ℝ in atTop, ∀ D : Data m48ServedParameters,
      D.x = x → D.logB = x ^ ε →
      D.logB ^ 2 * D.budget * x ^ σ < (D.m48ProjectedClearance 535919 : ℝ) := by
  obtain ⟨X, hX⟩ := eventual_strict_power_gap (1 / 2) (5 * ε + σ)
    (2 * (18480 * 535919 : ℝ)) hgap
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro D hDx hlog
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hS : 1 ≤ x ^ σ := Real.one_le_rpow hx1 hσ
  have hpow : D.logB ^ 5 * x ^ σ = x ^ (5 * ε + σ) := by
    rw [hlog, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
    congr 1 <;> ring
  have hmHalf : x ^ (1 / 2 : ℝ) ≤ (D.m : ℝ) := by
    rw [← hDx, Real.rpow_def_of_pos (Real.exp_pos D.logX)]
    change exp (log (exp D.logX) * (1 / 2 : ℝ)) ≤ (D.m : ℝ)
    rw [Real.log_exp, show D.logX * (1 / 2 : ℝ) = D.logX / 2 by ring]
    exact D.m_mem.1
  apply served_clearance_over_power_allowance D (x ^ σ) hS
  calc
    2 * (18480 * 535919 : ℝ) * D.logB ^ 5 * x ^ σ =
        (2 * (18480 * 535919 : ℝ)) * x ^ (5 * ε + σ) := by rw [← hpow]; ring
    _ < x ^ (1 / 2 : ℝ) := hX x hx
    _ ≤ (D.m : ℝ) := hmHalf

/-- The obstruction is uniform over all admissible second-scale rebases.
The original positive row dimension is essential for strict overpayment.
The constants and exponents are chosen before x, D, u and the row family. -/
theorem eventual_rebased_uniform_logprice_over_power_allowance (η ε σ : ℝ)
    (hε : 0 < ε) (_hε1 : ε < 1 / 100) (hσ : 0 ≤ σ)
    (hη : η ≤ 1 / 2) (hgap : 6 * ε + σ < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : Data m48ServedParameters),
      D.x = x → D.logB = x ^ ε → ∀ (u : ℝ) (hv : ValidRebase D u)
      (n : ℕ), 0 < n →
      (n : ℝ) * ((rebase D u hv).logB ^ 2 * (rebase D u hv).budget * x ^ σ) <
        (n : ℝ) * ((rebase D u hv).m48ProjectedClearance 535919 : ℝ) * Real.log (535919 : ℝ) := by
  have hgap' : 5 * ε + σ < 1 / 2 := by linarith only [hε, hη, hgap]
  filter_upwards [eventual_served_clearance_over_power_allowance ε σ hε hσ hgap'] with x hx
  intro D hDx hlog u hv n hn
  let D' := rebase D u hv
  have hDx' : D'.x = x := hDx
  have hlog' : D'.logB = x ^ ε := hlog
  have hprice := hx D' hDx' hlog'
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpLog : 1 ≤ Real.log (535919 : ℝ) :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr
      (Real.exp_one_lt_three.le.trans (by norm_num))
  exact (mul_lt_mul_of_pos_left hprice hn').trans_le
    (le_mul_of_one_le_right (by positivity) hpLog)

/-- A nonnegative allocation of all other costs cannot pay the uniform
matrix. The signed aggregate may contain negative terms; this theorem does
not assert they are nonnegative or rule out a proved compensating offset. -/
theorem eventual_no_nonnegative_uniform_price_allocation (η ε σ : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1 / 100) (hσ : 0 ≤ σ)
    (hη : η ≤ 1 / 2) (hgap : 6 * ε + σ < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : Data m48ServedParameters),
      D.x = x → D.logB = x ^ ε → ∀ (u : ℝ) (hv : ValidRebase D u)
      (n : ℕ), 0 < n → ∀ R : ℝ, 0 ≤ R →
      ¬ ((n : ℝ) * ((rebase D u hv).m48ProjectedClearance 535919 : ℝ) *
          Real.log (535919 : ℝ) + R ≤
        (n : ℝ) * ((rebase D u hv).logB ^ 2 * (rebase D u hv).budget * x ^ σ)) := by
  filter_upwards [eventual_rebased_uniform_logprice_over_power_allowance
    η ε σ hε hε1 hσ hη hgap] with x hx
  intro D hDx hlog u hv n hn R hR hbudget
  have hprice := hx D hDx hlog u hv n hn
  linarith only [hprice, hR, hbudget]

/-- The source scales already absorb twice the served-prime constant.
No additional largeness premise is imposed on the arithmetic datum. -/
theorem served_clearance_scale_absorption (D : Data m48ServedParameters) :
    2 * (18480 * 535919 : ℝ) * D.logB ^ 3 ≤ (D.m : ℝ) := by
  have hell : 64 ≤ D.logB := D.le_of_hasLogBound
  have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hell 6
  have hconstant : 2 * (18480 * 535919 : ℝ) ≤ D.logB ^ 6 := by
    norm_num at h6 ⊢
    linarith only [h6]
  calc
    2 * (18480 * 535919 : ℝ) * D.logB ^ 3 ≤ D.logB ^ 6 * D.logB ^ 3 :=
      mul_le_mul_of_nonneg_right hconstant (by positivity)
    _ = D.logB ^ 9 := by ring
    _ ≤ D.logB ^ 50 := pow_le_pow_right₀ (by linarith : 1 ≤ D.logB) (by decide)
    _ ≤ (D.m : ℝ) := D.logB_pow_fifty_le_m

/-- Price only r quotient pivots at the uniform exponent, compared with an
allowance for n rows. A paid price forces this quantitative rank bound.
Both zero ranks are included and no assumption on a minimum index is made. -/
theorem served_uniform_pivot_budget_bound (D : Data m48ServedParameters) (S : ℝ) (n r : ℕ)
    (hcost : (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * Real.log (535919 : ℝ) ≤
        (n : ℝ) * (D.logB ^ 2 * D.budget * S)) :
    (D.m : ℝ) * (r : ℝ) ≤
      2 * (18480 * 535919 : ℝ) * (n : ℝ) * D.logB ^ 5 * S := by
  have hB : 0 < D.budget := Data.HasLogBound.pos D
  have hell : 0 < D.logB := Data.HasLogBound.pos D
  have hlog : 1 ≤ Real.log (535919 : ℝ) :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr
      (Real.exp_one_lt_three.le.trans (by norm_num))
  have hprice : (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) ≤
      (n : ℝ) * (D.logB ^ 2 * D.budget * S) :=
    (le_mul_of_one_le_right (by positivity) hlog).trans hcost
  have hsource := mul_le_mul_of_nonneg_right (served_clearance_scaled_lower D) (Nat.cast_nonneg r)
  have hpaid := mul_le_mul_of_nonneg_left hprice
    (show 0 ≤ (18480 * 535919 : ℝ) * D.logB ^ 3 by positivity)
  have hscale := mul_le_mul_of_nonneg_right (served_clearance_scale_absorption D)
    (show 0 ≤ D.budget * (r : ℝ) by positivity)
  apply (mul_le_mul_iff_right₀ hB).mp
  nlinarith only [hsource, hpaid, hscale]

/-- On the actual M50 first scale, paying uniform clearance for r pivots
requires a vanishing fraction of the n rows when 5ε+σ<1/2. Under the frozen
budget 6ε+σ<η≤1/2, the exponent is strictly below -ε. This bounds the number
of uniformly priced pivots, not the least possible determinant price. -/
theorem served_uniform_pivot_density_at_scale (D : Data m48ServedParameters) (ε σ : ℝ)
    (hlog : D.logB = D.x ^ ε) (n r : ℕ)
    (hcost : (r : ℝ) * (D.m48ProjectedClearance 535919 : ℝ) * Real.log (535919 : ℝ) ≤
        (n : ℝ) * (D.logB ^ 2 * D.budget * D.x ^ σ)) :
    (r : ℝ) ≤
      2 * (18480 * 535919 : ℝ) * (n : ℝ) * D.x ^ (5 * ε + σ - 1 / 2) := by
  have hx : 0 < D.x := Real.exp_pos _
  have hmHalf : D.x ^ (1 / 2 : ℝ) ≤ (D.m : ℝ) := by
    rw [Real.rpow_def_of_pos hx]
    change exp (log (exp D.logX) * (1 / 2 : ℝ)) ≤ (D.m : ℝ)
    rw [Real.log_exp, show D.logX * (1 / 2 : ℝ) = D.logX / 2 by ring]
    exact D.m_mem.1
  have hpow : D.logB ^ 5 * D.x ^ σ = D.x ^ (5 * ε + σ) := by
    rw [hlog, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1 <;> ring
  have hbound := (mul_le_mul_of_nonneg_right hmHalf (Nat.cast_nonneg r)).trans
    (served_uniform_pivot_budget_bound D (D.x ^ σ) n r hcost)
  have hbound' : (r : ℝ) * D.x ^ (1 / 2 : ℝ) ≤
      2 * (18480 * 535919 : ℝ) * (n : ℝ) * D.x ^ (5 * ε + σ) := by
    calc
      (r : ℝ) * D.x ^ (1 / 2 : ℝ) = D.x ^ (1 / 2 : ℝ) * (r : ℝ) := mul_comm _ _
      _ ≤ 2 * (18480 * 535919 : ℝ) * (n : ℝ) * D.logB ^ 5 * D.x ^ σ := hbound
      _ = 2 * (18480 * 535919 : ℝ) * (n : ℝ) * D.x ^ (5 * ε + σ) := by
        rw [← hpow]
        ring
  calc
    (r : ℝ) ≤ (2 * (18480 * 535919 : ℝ) * (n : ℝ) * D.x ^ (5 * ε + σ)) /
        D.x ^ (1 / 2 : ℝ) := (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr hbound'
    _ = 2 * (18480 * 535919 : ℝ) * (n : ℝ) * D.x ^ (5 * ε + σ - 1 / 2) := by
      rw [Real.rpow_sub hx]
      ring

end Zeta23Arithmetic.Research.Step4Compression.S34Slack
