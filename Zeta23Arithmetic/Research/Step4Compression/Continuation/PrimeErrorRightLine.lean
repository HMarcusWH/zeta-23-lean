import Zeta23.Step4Compression.Analytic.Perron.WeightedRightLine
import Zeta23Arithmetic.Research.Step4Compression.Continuation.BoundaryPrimePopulation
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorDirichletSeries

/-! Mellin inversion for the original arithmetic weights and centering. -/
noncomputable section
open Real MeasureTheory
open Zeta23.Step4Compression.Analytic.Perron Zeta23.RHReference

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Meromorphic continuation of the actual Dirichlet series, with its one
principal pole and the regularized character logarithmic derivatives. -/
def primeErrorPerronSeries (d M : ℕ) [Fact d.Prime] [NeZero M] (s : ℂ) : ℂ :=
  (1 / (s-1)) / (M.totient : ℂ) + logDerivMean d M s + 1 / (M.totient : ℂ)

/-- The normalized integrand for the finite arithmetic error. -/
def primeErrorPerronIntegrand (d M : ℕ) [Fact d.Prime] [NeZero M] (x : ℝ) (s : ℂ) : ℂ :=
  primeErrorPerronSeries d M s * (perronRampTransform s * (x : ℂ) ^ (s-1))

private theorem rightLine_integrand (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hc : M.Coprime d) (x : ℝ) (hx : 0 < x) (t : ℝ) :
      LSeries (fun n => (lambdaClass d M n : ℂ)) (perronRightLine t) *
        (perronRampTransform (perronRightLine t) * (x : ℂ) ^ perronRightLine t) =
      (x : ℂ) * (primeErrorPerronSeries d M (perronRightLine t) *
        (perronRampTransform (perronRightLine t) * (x : ℂ) ^ (perronRightLine t - 1))) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have power (s : ℂ) : (x : ℂ) ^ s = (x : ℂ) ^ (s-1) * (x : ℂ) := by
    conv_lhs => rw [← sub_add_cancel s 1, Complex.cpow_add _ _ hxC, Complex.cpow_one]
  rw [lambdaClass_series_pole_and_regular d M hd hc (by norm_num [perronRightLine]), power]
  unfold primeErrorPerronSeries
  ring

theorem primeError_integrable_right (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hc : M.Coprime d) (x : ℝ) (hx : 0 < x) :
    Integrable fun t : ℝ => primeErrorPerronIntegrand d M x (perronRightLine t) := by
  have hb := integrable_weighted_right_line (lambdaClass d M)
    (lambdaClass_character_series d M (s := (2 : ℂ)) (by norm_num)).LSeriesSummable hx
  simp_rw [rightLine_integrand d M hd hc x hx] at hb
  have h := hb.const_mul (x : ℂ)⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul,
    primeErrorPerronIntegrand] using h

/-- The normalized complex right line equals the real weighted prime sum
before centering. -/
theorem primeError_right_line_finite_sum (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hc : M.Coprime d) (x : ℝ) (hx : 0 < x) :
    (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, primeErrorPerronIntegrand d M x (perronRightLine t)) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lambdaClass d M n * (1 / (n : ℝ) - 1/x) : ℝ) : ℂ) := by
  let a := lambdaClass d M
  have ha : a 0 = 0 := by
    have h := lambdaClass_nonneg_and_abs_le d M 0
    exact abs_nonpos_iff.mp (by simpa using h.2 : |lambdaClass d M 0| ≤ 0)
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h := rightLine_eq_weighted_ramp a ha
    (lambdaClass_character_series d M (s := (2 : ℂ)) (by norm_num)).LSeriesSummable hx
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (x / (n : ℝ) - 1)) =
      x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (1 / (n : ℝ) - 1/x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    field_simp [hx.ne', hp.ne']
  change _ * (∫ t : ℝ, LSeries (fun n => (lambdaClass d M n : ℂ)) (perronRightLine t) * _) = _ at h
  simp_rw [rightLine_integrand d M hd hc x hx] at h
  rw [MeasureTheory.integral_const_mul, hsum, Complex.ofReal_mul] at h
  exact mul_left_cancel₀ hxC ((mul_left_comm _ _ _).trans h)

/-- The scaled right-line integral is exactly the original centered prime
error for every positive real cutoff. The pole and the arithmetic centering
are displayed separately so that the same integrand can be shifted. -/
theorem primeError_eq_right_line (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hc : M.Coprime d) (x : ℝ) (hx : 0 < x) :
    primeError d M x =
      ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, primeErrorPerronSeries d M (perronRightLine t) *
        (perronRampTransform (perronRightLine t) * (x : ℂ) ^ (perronRightLine t - 1))).re
        - Real.log x / M.totient - (logDerivMean d M 1).re := by
  rw [primeError_centered_kernel d M x hx]
  change _ = ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, primeErrorPerronIntegrand d M x (perronRightLine t)).re -
    Real.log x / M.totient - (logDerivMean d M 1).re
  rw [primeError_right_line_finite_sum d M hd hc x hx, Complex.ofReal_re]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
