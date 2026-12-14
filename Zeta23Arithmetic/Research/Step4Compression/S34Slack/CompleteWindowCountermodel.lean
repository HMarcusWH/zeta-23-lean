import Zeta23.Step4Compression.Common.Definitions
import Zeta23.Step4Compression.Analytic.GWIN.FixedPrimeTail

/-! An analytic countermodel to forming complete first-scale windows from
cofinal isolated good points and a signed second-scale selector.

This is an abstract pair of fixed functions. No identity with actual
primeError and no IsPolar instance is asserted. The exact generic
balancedResidualAt definition is imported, not copied or weakened.

The model has an eighth-power tail and cofinal balanced zeros. Below the
tolerance 3/8, every sufficiently late complete window contains a failing
point, for every fixed C and every proposed coefficient at that point.
At and above 3/8, all first scales at least 2 are balanced.

Literal expectations were committed locally before this candidate in
135097890356eb9ca2cb8d084d45d6d25aef095e.
-/
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack.CompleteWindowCountermodel
open Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Analytic.GWIN
open Filter Set Real
noncomputable section

def counterError (x : ℝ) : ℝ :=
  x ^ (-(1 / 8) : ℝ) * (Real.sin (Real.pi * Real.log x)) ^ 2

private theorem counterError_nonneg (x : ℝ) (hx : 0 < x) :
    0 ≤ counterError x :=
  mul_nonneg (Real.rpow_nonneg hx.le _) (sq_nonneg _)

private theorem counterError_abs_le (x : ℝ) (hx : 0 < x) :
    |counterError x| ≤ x ^ (-(1 / 8) : ℝ) := by
  rw [abs_of_nonneg (counterError_nonneg x hx)]
  calc
    counterError x ≤ x ^ (-(1 / 8) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (Real.rpow_nonneg hx.le _)
    _ = _ := mul_one _

private theorem counterError_exp_int (n : ℤ) : counterError (Real.exp (n : ℝ)) = 0 := by
  rw [counterError, Real.log_exp, mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi]
  norm_num

private theorem counterError_exp_half (n : ℤ) :
    counterError (Real.exp ((n : ℝ) + 1 / 2)) =
      (Real.exp ((n : ℝ) + 1 / 2)) ^ (-(1 / 8) : ℝ) := by
  have hcos : (Real.cos ((n : ℝ) * Real.pi)) ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi)
    simpa only [Real.sin_int_mul_pi, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using h
  rw [counterError, Real.log_exp,
    show Real.pi * ((n : ℝ) + 1 / 2) = (n : ℝ) * Real.pi + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, hcos, mul_one]

private theorem integer_in_second_window (T : ℝ) (hT : 2 ≤ T) :
    ∃ n : ℤ, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ T ^ 2 := by
  refine ⟨Int.ceil T, Int.le_ceil T, ?_⟩
  have hceil := Int.ceil_lt_add_one T
  have hprod : 0 ≤ (T - 2) * T :=
    mul_nonneg (sub_nonneg.mpr hT) (by linarith)
  have hbound : T + 1 ≤ T ^ 2 := by nlinarith [hprod]
  exact hceil.le.trans hbound

/-- The absolute-tail constant is 1, independent of all horizons. -/
theorem eighth_power_tail : EighthPowerTail counterError := by
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [one_mul] using counterError_abs_le x (by linarith)

/-- One integer u works for all allowed coefficients at the given T. -/
theorem signed_selector (T : ℝ) (hT : 2 ≤ T) :
    ∃ u ∈ Icc T (T ^ 2), ∀ A ∈ Icc 0 (Real.exp T),
      counterError (Real.exp u) - A * 0 ≤ Real.exp (-T) := by
  obtain ⟨n, hn0, hn1⟩ := integer_in_second_window T hT
  refine ⟨(n : ℝ), ⟨hn0, hn1⟩, ?_⟩
  intro A _
  rw [counterError_exp_int, mul_zero, sub_zero]
  exact (Real.exp_pos _).le

/-- The same C=1 and A=0 give cofinal first-scale balanced points. -/
theorem cofinal_balanced_zeros (s : ℝ) (_hs : 0 < s) :
    ∀ B : ℝ, ∃ x : ℝ, max B 2 ≤ x ∧
      balancedResidualAt counterError (fun _ : ℝ => 0) 1 s x := by
  intro B
  let n : ℤ := Int.ceil (Real.log (max B 2))
  have hmax : 0 < max B (2 : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlarge : max B (2 : ℝ) ≤ Real.exp (n : ℝ) := by
    calc
      max B (2 : ℝ) = Real.exp (Real.log (max B 2)) := (Real.exp_log hmax).symm
      _ ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr (Int.le_ceil _)
  refine ⟨Real.exp (n : ℝ), hlarge, 0, le_rfl, (Real.exp_pos _).le, ?_⟩
  intro u _ _
  have hnonneg := counterError_nonneg (Real.exp u) (Real.exp_pos u)
  have hpow : 0 ≤ (Real.exp (n : ℝ)) ^ (-1 / 2 + s) :=
    Real.rpow_nonneg (Real.exp_pos _).le _
  rw [counterError_exp_int, mul_zero, add_zero, one_mul]
  linarith

/-- Explicit finite-window failure below 3/8. A half-integer logarithmic
first scale is a peak, and an integer logarithmic second scale is a zero.
The violating second scale does not depend on the proposed coefficient. -/
theorem complete_window_failure (s C Y : ℝ) (hs : 0 < s) (hslt : s < 3 / 8)
    (hC : 0 < C) (hY : Real.exp 2 ≤ Y) (hbudget : C < Y ^ (3 / 8 - s)) :
    ∃ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)),
      ¬ balancedResidualAt counterError (fun _ : ℝ => 0) C s x := by
  have hYpos : 0 < Y := (Real.exp_pos 2).trans_le hY
  have hlog : 2 ≤ Real.log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hY
  let n : ℤ := Int.ceil (Real.log Y - 1 / 2)
  let v : ℝ := (n : ℝ) + 1 / 2
  let x : ℝ := Real.exp v
  have hvlow : Real.log Y ≤ v := by
    have h := Int.le_ceil (Real.log Y - 1 / 2)
    dsimp [v, n]
    linarith
  have hvhigh : v ≤ (3 / 2 : ℝ) * Real.log Y := by
    have h := Int.ceil_lt_add_one (Real.log Y - 1 / 2)
    dsimp [v, n]
    linarith
  have hyx : Y ≤ x := by
    calc
      Y = Real.exp (Real.log Y) := (Real.exp_log hYpos).symm
      _ ≤ x := Real.exp_le_exp.mpr hvlow
  have hxy : x ≤ Y ^ (3 / 2 : ℝ) := by
    change Real.exp v ≤ Y ^ (3 / 2 : ℝ)
    rw [Real.rpow_def_of_pos hYpos]
    apply Real.exp_le_exp.mpr
    linarith
  have hxpos : 0 < x := Real.exp_pos v
  have hxlog : 2 ≤ Real.log x := by
    change 2 ≤ Real.log (Real.exp v)
    rw [Real.log_exp]
    exact hlog.trans hvlow
  have hexact : counterError x = x ^ (-(1 / 8) : ℝ) := counterError_exp_half n
  have hgap : C < x ^ (3 / 8 - s) := hbudget.trans_le
    (Real.rpow_le_rpow hYpos.le hyx (by linarith))
  have hscale : x ^ (-(1 / 8) : ℝ) = x ^ (3 / 8 - s) * x ^ (-1 / 2 + s) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have hbad : C * x ^ (-1 / 2 + s) < counterError x := by
    rw [hexact, hscale]
    exact mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hxpos _)
  refine ⟨x, ⟨hyx, hxy⟩, ?_⟩
  intro hbal
  obtain ⟨A, _, _, hall⟩ := hbal
  obtain ⟨m, hm0, hm1⟩ := integer_in_second_window
    ((10 ^ 6 : ℝ) * Real.log x) (by nlinarith)
  have hh := hall (m : ℝ) hm0 hm1
  rw [counterError_exp_int, mul_zero, add_zero, sub_zero] at hh
  exact (not_le_of_gt hbad) hh

/-- Every fixed C eventually fails on every complete first-scale window. -/
theorem eventual_complete_window_failure (s C : ℝ) (hs : 0 < s)
    (hslt : s < 3 / 8) (hC : 0 < C) :
    ∀ᶠ Y : ℝ in atTop, ∃ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)),
      ¬ balancedResidualAt counterError (fun _ : ℝ => 0) C s x := by
  have hgrow : Tendsto (fun Y : ℝ => Y ^ (3 / 8 - s)) atTop atTop :=
    tendsto_rpow_atTop (by linarith : 0 < 3 / 8 - s)
  filter_upwards [eventually_ge_atTop (Real.exp 2),
    hgrow.eventually (eventually_gt_atTop C)] with Y hY hbudget
  exact complete_window_failure s C Y hs hslt hC hY hbudget

/-- The boundary is sharp for this model: the same C=1 and A=0 work at
every first scale at least 2 once s reaches 3/8. -/
theorem boundary_complete_windows (s : ℝ) (hs : 3 / 8 ≤ s) :
    ∀ x : ℝ, 2 ≤ x → balancedResidualAt counterError (fun _ : ℝ => 0) 1 s x := by
  intro x hx
  have hxpos : 0 < x := by linarith
  have hb : counterError x ≤ x ^ (-(1 / 8) : ℝ) :=
    (le_abs_self _).trans (counterError_abs_le x hxpos)
  have hp : x ^ (-(1 / 8) : ℝ) ≤ x ^ (-1 / 2 + s) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by linarith)
  refine ⟨0, le_rfl, (Real.exp_pos _).le, ?_⟩
  intro u _ _
  have hu := counterError_nonneg (Real.exp u) (Real.exp_pos u)
  have hres : counterError x - counterError (Real.exp u) ≤ counterError x :=
    sub_le_self _ hu
  simpa only [mul_zero, add_zero, one_mul] using hres.trans (hb.trans hp)

end
end Zeta23Arithmetic.Research.Step4Compression.S34Slack.CompleteWindowCountermodel
