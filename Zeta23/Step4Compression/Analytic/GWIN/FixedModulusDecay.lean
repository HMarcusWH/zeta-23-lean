module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Fixed power errors inside a Vinogradov--Korobov count bound

These are real asymptotic estimates, not the prime number theorem in arithmetic
progressions. They supply the absorption step when a fixed conductor estimate
contains an exceptional-zero term or a prime-power correction. The strict
condition `beta < 1` is indispensable. No bound uniform in `beta` or in a
conductor is asserted.

External mathematical context: Thorner--Zaman, *Refinements to the prime number
theorem for arithmetic progressions*, arXiv:2108.10878v2, Corollary 1.4 and
Remark 1.5. Their analytic theorem is not imported or assumed here.
-/

public section
noncomputable section
open Real Filter

namespace Zeta23.Step4Compression.Analytic.GWIN

/-- A fixed power saving, with any fixed logarithmic power and positive
constant, is eventually smaller than the exact unnormalized VK rate. This
absorbs `C * x^beta` for a fixed exceptional zero `beta < 1`, as well as
`C * sqrt x * (log x)^2` from prime powers. -/
theorem fixed_power_log_absorption {C c beta B : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hbeta : beta < 1) :
    ∀ᶠ x : ℝ in atTop,
      C * x ^ beta * (log x) ^ B ≤
        x * exp (-c * ((log x) ^ (3 / 5 : ℝ) /
          (log (log x)) ^ (1 / 5 : ℝ))) := by
  let delta : ℝ := 1 - beta
  have hdelta : 0 < delta := sub_pos.mpr hbeta
  have hthird : 0 < delta / 3 := div_pos hdelta (by norm_num)
  have hB : 0 < |B| + 1 := by positivity
  have hepsilon : 0 < (delta / 3) / (|B| + 1) := div_pos hthird hB
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound hepsilon
  have linearGrow : Tendsto (fun u : ℝ => (delta / 3) * u) atTop atTop :=
    tendsto_id.const_mul_atTop hthird
  have powerGrow : Tendsto (fun u : ℝ => (delta / 3) * u ^ (2 / 5 : ℝ))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop hthird
  have logarithmic : ∀ᶠ u : ℝ in atTop,
      C * exp (beta * u) * u ^ B ≤
        exp u * exp (-c * (u ^ (3 / 5 : ℝ) / (log u) ^ (1 / 5 : ℝ))) := by
    filter_upwards [small, linearGrow.eventually_ge_atTop (log C),
      powerGrow.eventually_ge_atTop c, tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_gt_atTop (1 : ℝ)] with u hlog hconstant hpower hlogOne hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hlog0 : 0 < log u := log_pos hu
    have hlog' : log u ≤ ((delta / 3) / (|B| + 1)) * u := by
      simpa only [Real.norm_eq_abs, abs_of_pos hlog0, rpow_one,
        abs_of_pos hu0] using hlog
    have hlogTerm : B * log u ≤ (delta / 3) * u := by
      calc
        B * log u ≤ (|B| + 1) * log u :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) hlog0.le
        _ ≤ (|B| + 1) * (((delta / 3) / (|B| + 1)) * u) :=
          mul_le_mul_of_nonneg_left hlog' hB.le
        _ = (delta / 3) * u := by field_simp [ne_of_gt hB]
    have hdenom : 1 ≤ (log u) ^ (1 / 5 : ℝ) :=
      one_le_rpow hlogOne (by norm_num)
    have hrate : c * (u ^ (3 / 5 : ℝ) / (log u) ^ (1 / 5 : ℝ)) ≤
        (delta / 3) * u := by
      calc
        _ ≤ c * u ^ (3 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (div_le_self (rpow_nonneg hu0.le (3 / 5 : ℝ)) hdenom) hc.le
        _ ≤ ((delta / 3) * u ^ (2 / 5 : ℝ)) * u ^ (3 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right hpower (rpow_pos_of_pos hu0 _).le
        _ = (delta / 3) * u := by
          rw [mul_assoc, ← Real.rpow_add hu0]
          norm_num
    calc
      C * exp (beta * u) * u ^ B =
          exp (log C + beta * u + B * log u) := by
        rw [exp_add, exp_add, exp_log hC, Real.rpow_def_of_pos hu0]
        rw [mul_comm B (log u)]
      _ ≤ exp (u + -c * (u ^ (3 / 5 : ℝ) / (log u) ^ (1 / 5 : ℝ))) := by
        apply exp_le_exp.mpr
        dsimp only [delta] at hconstant hlogTerm hrate
        linarith only [hconstant, hlogTerm, hrate]
      _ = exp u * exp (-c * (u ^ (3 / 5 : ℝ) / (log u) ^ (1 / 5 : ℝ))) :=
        exp_add _ _
  filter_upwards [tendsto_log_atTop.eventually logarithmic,
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  simpa only [Real.rpow_def_of_pos hx0, exp_log hx0,
    mul_comm beta (log x)] using hx

/-- At the endpoint `beta = 1`, even the error `x` cannot be absorbed.
This gives a strict-boundary check for the preceding theorem. -/
theorem linear_error_not_absorbed {c : ℝ} (hc : 0 < c) :
    ¬ (∀ᶠ x : ℝ in atTop,
      x ≤ x * exp (-c * ((log x) ^ (3 / 5 : ℝ) /
        (log (log x)) ^ (1 / 5 : ℝ)))) := by
  intro h
  have strict : ∀ᶠ x : ℝ in atTop,
      x * exp (-c * ((log x) ^ (3 / 5 : ℝ) /
        (log (log x)) ^ (1 / 5 : ℝ))) < x := by
    filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with x hlog hx
    have hlog0 : 0 < log x := zero_lt_one.trans hlog
    have hloglog0 : 0 < log (log x) := log_pos hlog
    have hrate0 : 0 < (log x) ^ (3 / 5 : ℝ) /
        (log (log x)) ^ (1 / 5 : ℝ) :=
      div_pos (rpow_pos_of_pos hlog0 _) (rpow_pos_of_pos hloglog0 _)
    have hexp : exp (-c * ((log x) ^ (3 / 5 : ℝ) /
        (log (log x)) ^ (1 / 5 : ℝ))) < 1 :=
      exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hrate0)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hexp hx
  obtain ⟨x, hupper, hlower⟩ := (h.and strict).exists
  exact (not_lt_of_ge hupper) hlower

end Zeta23.Step4Compression.Analytic.GWIN
