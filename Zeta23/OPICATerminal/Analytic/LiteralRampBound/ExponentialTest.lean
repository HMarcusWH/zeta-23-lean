/-
Released under Apache 2.0 as described in LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Zeta23.Poisson.PaperFT
import Zeta23.ExplicitFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

noncomputable section

namespace Zeta23.OPICATerminal.LiteralRampBound

open Complex MeasureTheory Set
open scoped Interval

/-- Even compact test for the normalized von Mangoldt ramp. -/
def exponentialRampTest (x : ℝ) (u : ℝ) : ℂ :=
  ((max (Real.exp (-|u| / 2) - x⁻¹ * Real.exp (|u| / 2)) 0 / 2 : ℝ) : ℂ)

theorem exponentialRampTest_continuous (x : ℝ) : Continuous (exponentialRampTest x) :=
  Complex.continuous_ofReal.comp (by fun_prop)

private theorem rampBracket_factor (x u : ℝ) :
    Real.exp (-|u| / 2) - x⁻¹ * Real.exp (|u| / 2) =
      Real.exp (-|u| / 2) * (1 - Real.exp |u| / x) := by
  have he : Real.exp (-|u| / 2) * Real.exp |u| = Real.exp (|u| / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_sub, mul_one, ← mul_div_assoc, he, div_eq_mul_inv, mul_comm x⁻¹]
  simp only [div_eq_mul_inv]

private theorem exponentialRampTest_eq_zero {x u : ℝ} (hx : 0 < x)
    (hu : Real.log x ≤ |u|) : exponentialRampTest x u = 0 := by
  have h : x ≤ Real.exp |u| := (Real.log_le_iff_le_exp hx).mp hu
  unfold exponentialRampTest
  rw [rampBracket_factor, max_eq_right (mul_nonpos_of_nonneg_of_nonpos
    (Real.exp_pos _).le (sub_nonpos.mpr ((one_le_div hx).mpr h)))]
  simp

private theorem exponentialRampTest_eq_exp {x u : ℝ} (hx : 0 < x)
    (hu : |u| ≤ Real.log x) :
    exponentialRampTest x u =
      (((Real.exp (-|u| / 2) - x⁻¹ * Real.exp (|u| / 2)) / 2 : ℝ) : ℂ) := by
  have h : Real.exp |u| ≤ x := (Real.le_log_iff_exp_le hx).mp hu
  unfold exponentialRampTest
  congr 2
  apply max_eq_left
  rw [rampBracket_factor]
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((div_le_one hx).mpr h))

private theorem exponentialRampTest_support_open {x : ℝ} (hx : 0 < x) :
    Function.support (exponentialRampTest x) ⊆ Set.Ioo (-Real.log x) (Real.log x) := by
  intro u hu
  exact abs_lt.mp (lt_of_not_ge (fun h => hu (exponentialRampTest_eq_zero hx h)))

theorem exponentialRampTest_support {x : ℝ} (hx : 2 ≤ x) :
    tsupport (exponentialRampTest x) ⊆ Set.Icc (-Real.log x) (Real.log x) :=
  closure_minimal
    (fun _ hu => Ioo_subset_Icc_self (exponentialRampTest_support_open (by linarith) hu))
    isClosed_Icc

theorem exponentialRampTest_hasCompactSupport {x : ℝ} (hx : 2 ≤ x) :
    HasCompactSupport (exponentialRampTest x) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (exponentialRampTest_support hx)

private def halfRampIntegrand (x : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  Complex.exp ((s - 1) * u) - (x : ℂ)⁻¹ * Complex.exp (s * u)

private theorem rampTest_mul_exp_pos {x u : ℝ} (hx : 0 < x) (hu : u ∈ Icc 0 (Real.log x))
    (c : ℂ) :
    exponentialRampTest x u * Complex.exp (c * u) =
      halfRampIntegrand x (1/2+c) u / 2 := by
  rw [exponentialRampTest_eq_exp hx (by rw [abs_of_nonneg hu.1]; exact hu.2), halfRampIntegrand,
    abs_of_nonneg hu.1]
  push_cast
  have hminus : (- (u : ℂ) / 2) + c * u = (1/2+c-1) * u := by ring
  have hplus : (u : ℂ) / 2 + c * u = (1/2+c) * u := by ring
  calc
    _ = (Complex.exp (-(u : ℂ) / 2) * Complex.exp (c * u) -
        (x : ℂ)⁻¹ * (Complex.exp ((u : ℂ) / 2) * Complex.exp (c * u))) / 2 := by
          ring
    _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, hminus, hplus]

private theorem paperFT_exponentialRampTest_split {x : ℝ} (hx : 2 ≤ x) (z : ℂ) :
    paperFT (exponentialRampTest x) z =
      ((∫ u in 0..Real.log x, halfRampIntegrand x (1/2+I*z) u) +
       (∫ u in 0..Real.log x, halfRampIntegrand x (1/2-I*z) u)) / 2 := by
  let T := Real.log x
  have hx0 : 0 < x := by linarith
  have hT : 0 ≤ T := Real.log_nonneg (by linarith)
  let f : ℝ → ℂ := fun u => exponentialRampTest x u * Complex.exp (I*z*u)
  have hcont : Continuous f :=
    (exponentialRampTest_continuous x).mul (by fun_prop)
  have hsupp : Function.support f ⊆ Ioc (-T) T := by
    intro u hu
    have hku : exponentialRampTest x u ≠ 0 := fun he => hu (by simp [f, he])
    exact Ioo_subset_Ioc_self (exponentialRampTest_support_open hx0 hku)
  change (∫ u, f u) = _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
  have hleft : (∫ u in -T..0, f u) = ∫ u in 0..T, halfRampIntegrand x (1/2-I*z) u / 2 := by
    have hreflect : (∫ u in -T..0, f u) = ∫ u in 0..T, f (-u) := by
      rw [intervalIntegral.integral_comp_neg, neg_zero]
    rw [hreflect]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hT] at hu
    have huv : exponentialRampTest x (-u) = exponentialRampTest x u := by
      simp [exponentialRampTest]
    change exponentialRampTest x (-u) * Complex.exp (I * z * ((-u : ℝ) : ℂ)) = _
    rw [huv, show I * z * ((-u : ℝ) : ℂ) = (-(I*z)) * u by push_cast; ring]
    simpa only [sub_eq_add_neg] using rampTest_mul_exp_pos hx0 hu (-(I*z))
  have hright : (∫ u in 0..T, f u) = ∫ u in 0..T, halfRampIntegrand x (1/2+I*z) u / 2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hT] at hu
    exact rampTest_mul_exp_pos hx0 hu (I*z)
  rw [hleft, hright]
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  ring

private theorem exp_mul_log_eq_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    Complex.exp (s * (Real.log x : ℂ)) = (x : ℂ)^s := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

private theorem intervalIntegral_halfRampIntegrand (x : ℝ) (s : ℂ) :
    (∫ u in 0..Real.log x, halfRampIntegrand x s u) =
      (∫ u in 0..Real.log x, Complex.exp ((s-1)*u)) -
        (x : ℂ)⁻¹ * ∫ u in 0..Real.log x, Complex.exp (s*u) := by
  unfold halfRampIntegrand
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

private theorem intervalIntegral_halfRampIntegrand_eq_cpow {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (∫ u in 0..Real.log x, halfRampIntegrand x s u) =
      ((x : ℂ)^(s-1) - 1) / (s-1) - (x : ℂ)⁻¹ * ((x : ℂ)^s - 1) / s := by
  rw [intervalIntegral_halfRampIntegrand, integral_exp_mul_complex (sub_ne_zero.mpr hs1),
    integral_exp_mul_complex hs0, exp_mul_log_eq_cpow hx, exp_mul_log_eq_cpow hx]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- Exact paper Fourier transform away from the two removable poles. -/
theorem paperFT_exponentialRampTest {x : ℝ} (hx : 2 ≤ x) (z : ℂ)
    (hs0 : (1/2 + Complex.I*z : ℂ) ≠ 0)
    (hs1 : (1/2 + Complex.I*z : ℂ) ≠ 1) :
    paperFT (exponentialRampTest x) z =
      ((x : ℂ)^(1/2+Complex.I*z-1) + (x : ℂ)^(-(1/2+Complex.I*z)) -
        (1+(x:ℂ)⁻¹)) / (2*(1/2+Complex.I*z)*(1/2+Complex.I*z-1)) := by
  have hx0 : 0 < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  rw [paperFT_exponentialRampTest_split hx]
  set s : ℂ := 1/2+I*z with hs
  have hreflect : (1/2 - I*z : ℂ) = 1-s := by rw [hs]; ring
  have hreflect₁ : 1 - s ≠ 1 := by
    intro h
    apply hs0
    change s = 0
    linear_combination -h
  rw [hreflect, intervalIntegral_halfRampIntegrand_eq_cpow hx0 hs0 hs1,
    intervalIntegral_halfRampIntegrand_eq_cpow hx0
      (sub_ne_zero.mpr (Ne.symm hs1)) hreflect₁]
  rw [show 1-s-1 = -s by ring]
  have hA : (x : ℂ)^(s-1) = (x : ℂ)^s * (x : ℂ)⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hxc, Complex.cpow_neg, Complex.cpow_one]
  have hB : (x : ℂ)^(1-s) = (x : ℂ) * (x : ℂ)^(-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hxc, Complex.cpow_one]
  rw [hA, hB]
  have hs' : s-1 ≠ 0 := sub_ne_zero.mpr hs1
  have hs'' : 1-s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp [hxc, hs0, hs', hs'', neg_ne_zero.mpr hs0] <;> ring


private theorem intervalIntegral_halfRampIntegrand_zero {x : ℝ} (hx : 0 < x) :
    (∫ u in 0..Real.log x, halfRampIntegrand x 0 u) =
      1 - (x : ℂ)⁻¹ - (x : ℂ)⁻¹ * (Real.log x : ℂ) := by
  rw [intervalIntegral_halfRampIntegrand]
  simp only [zero_sub, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul, mul_one]
  rw [integral_exp_mul_complex (by norm_num : (-1 : ℂ) ≠ 0),
    exp_mul_log_eq_cpow hx, Complex.cpow_neg_one]
  simp <;> ring

private theorem intervalIntegral_halfRampIntegrand_one {x : ℝ} (hx : 0 < x) :
    (∫ u in 0..Real.log x, halfRampIntegrand x 1 u) =
      (Real.log x : ℂ) - 1 + (x : ℂ)⁻¹ := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [intervalIntegral_halfRampIntegrand]
  simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul, mul_one]
  rw [integral_exp_mul_complex (one_ne_zero : (1 : ℂ) ≠ 0),
    exp_mul_log_eq_cpow hx, Complex.cpow_one]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_one]
  field_simp [hxc] <;> ring

/-- The two removable values are obtained by integration at the poles. -/
theorem exponentialRampTest_pole_sum {x : ℝ} (hx : 2 ≤ x) :
    paperFT (exponentialRampTest x) (I/2) + paperFT (exponentialRampTest x) (-I/2) =
      (((1-x⁻¹)*Real.log x : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have h0 : (1/2 + I * (I/2) : ℂ) = 0 := by linear_combination Complex.I_sq / 2
  have h1 : (1/2 - I * (I/2) : ℂ) = 1 := by linear_combination -Complex.I_sq / 2
  have h1' : (1/2 + I * (-I/2) : ℂ) = 1 := by linear_combination -Complex.I_sq / 2
  have h0' : (1/2 - I * (-I/2) : ℂ) = 0 := by linear_combination Complex.I_sq / 2
  rw [paperFT_exponentialRampTest_split hx, paperFT_exponentialRampTest_split hx,
    h0, h1, h1', h0', intervalIntegral_halfRampIntegrand_zero hx0,
    intervalIntegral_halfRampIntegrand_one hx0]
  push_cast
  ring

/-- Exact transform on the real axis, in the no-2π paper convention. -/
theorem paperFT_exponentialRampTest_real_freq {x : ℝ} (hx : 2 ≤ x) (r : ℝ) :
    paperFT (exponentialRampTest x) (r : ℂ) =
      (((1 + x⁻¹ - 2 * x ^ (-(1/2 : ℝ)) * Real.cos (r * Real.log x)) /
        (2 * (r^2 + 1/4)) : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hre : (1/2 + I * (r : ℂ) : ℂ).re = 1/2 := by
    norm_num [Complex.add_re, Complex.mul_re, Complex.div_re]
  have hs0 : (1/2 + I * (r : ℂ) : ℂ) ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hre
    norm_num at hre
  have hs1 : (1/2 + I * (r : ℂ) : ℂ) ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hre
    norm_num at hre
  rw [paperFT_exponentialRampTest hx _ hs0 hs1, ← exp_mul_log_eq_cpow hx0,
    ← exp_mul_log_eq_cpow hx0]
  push_cast
  have hden : (2*(1/2+I*(r:ℂ))*(1/2+I*(r:ℂ)-1) : ℂ) = -(2*(r^2+1/4)) := by
    linear_combination (2*(r:ℂ)^2) * Complex.I_sq
  have hbase : Complex.exp (-(Real.log x : ℂ)/2) = ((x ^ (-(1/2 : ℝ)) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hx0, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hplus : (1/2+I*(r:ℂ)-1) * (Real.log x : ℂ) =
      -(Real.log x : ℂ)/2 + ((r:ℂ) * Real.log x) * I := by ring
  have hminus : -(1/2+I*(r:ℂ)) * (Real.log x : ℂ) =
      -(Real.log x : ℂ)/2 + (-((r:ℂ) * Real.log x)) * I := by ring
  rw [hden, hplus, hminus, Complex.exp_add, Complex.exp_add, hbase, Complex.cos]
  rw [div_neg]
  congr 1
  ring

theorem paperFT_exponentialRampTest_zero_freq {x : ℝ} (hx : 2 ≤ x) :
    paperFT (exponentialRampTest x) 0 = ((2 * (1 + x⁻¹ -
      2 * x ^ (-(1/2 : ℝ))) : ℝ) : ℂ) := by
  simpa [div_eq_mul_inv, mul_comm (2 : ℝ), show (2 : ℂ)⁻¹ * 4 = 2 by norm_num] using
    paperFT_exponentialRampTest_real_freq hx (0 : ℝ)

open scoped ArithmeticFunction

private theorem exp_half_log_eq_sqrt {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x / 2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  ring

private theorem exponentialRampTest_prime_summand {x : ℝ} (hx : 2 ≤ x) {n : ℕ}
    (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) :
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (exponentialRampTest x (Real.log n) + exponentialRampTest x (-Real.log n)) =
      ((ArithmeticFunction.vonMangoldt n * (1/(n:ℝ) - 1/x) : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsupp : |Real.log n| ≤ Real.log x := by
    rw [abs_of_nonneg hlog]
    exact Real.log_le_log hn0 hnx
  have hneg : exponentialRampTest x (-Real.log n) = exponentialRampTest x (Real.log n) := by
    simp [exponentialRampTest]
  rw [hneg, exponentialRampTest_eq_exp hx0 hsupp, abs_of_nonneg hlog,
    show -Real.log n/2 = -(Real.log n/2) by ring, Real.exp_neg,
    exp_half_log_eq_sqrt hn0]
  rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 1
  let r := Real.sqrt (n : ℝ)
  change ArithmeticFunction.vonMangoldt n / r *
    ((r⁻¹ - x⁻¹ * r) / 2 + (r⁻¹ - x⁻¹ * r) / 2) =
      ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) - 1 / x)
  have hsq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  rw [← hsq]
  have hroot : r ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  field_simp [hx0.ne', hroot] <;> ring

/-- The arithmetic channel in the literature explicit formula is exactly the finite
normalized literal ramp, including the prime-power terms at the inclusive floor. -/
theorem exponentialRampTest_prime_sum {x : ℝ} (hx : 2 ≤ x) :
    (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (exponentialRampTest x (Real.log n) + exponentialRampTest x (-Real.log n))) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt n * (1/(n:ℝ) - 1/x) : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊), Complex.ofReal_sum]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
    exact exponentialRampTest_prime_summand hx hn1 ((Nat.le_floor_iff hx0.le).mp hnx)
  · intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hnx : x < (n : ℝ) := by
      apply lt_of_not_ge
      intro hnx
      exact hn (Finset.mem_Icc.mpr ⟨hn1, (Nat.le_floor_iff hx0.le).mpr hnx⟩)
    have hlog : Real.log x ≤ Real.log n := Real.log_le_log hx0 hnx.le
    have h1 : exponentialRampTest x (Real.log n) = 0 :=
      exponentialRampTest_eq_zero hx0 (hlog.trans (le_abs_self _))
    have h2 : exponentialRampTest x (-Real.log n) = 0 :=
      exponentialRampTest_eq_zero hx0 (by simpa only [abs_neg] using hlog.trans (le_abs_self _))
    simp [h1, h2]

end Zeta23.OPICATerminal.LiteralRampBound
