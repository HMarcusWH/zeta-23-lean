import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Set MeasureTheory Real

namespace GWINQualification

/-- Positive-rate real Gamma mass, independent of IsPolar. -/
theorem real_gamma_integral (k : ℕ) (r : ℝ) (hr : 0<r) :
    (∫ v : ℝ in Ioi 0,v^k*exp (-r*v))=(k.factorial:ℝ)/r^(k+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k:ℝ)+1) (r := r) (by positivity) hr
  rw [show (k:ℝ)+1-1=(k:ℝ) by ring] at h
  simp only [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have hcast : ((k:ℝ)+1) = ((k+1:ℕ):ℝ) := by simp
  rw [hcast, Real.rpow_natCast, one_div, inv_pow] at h
  rw [div_eq_mul_inv, mul_comm (k.factorial : ℝ)]
  simpa only [neg_mul] using h

theorem real_gamma_integrable (k : ℕ) (r : ℝ) (hr : 0<r) :
    IntegrableOn (fun v : ℝ=>v^k*exp (-r*v)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [real_gamma_integral k r hr]
  positivity

-- Independent type consumers use explicit functions, domains and constants.
example (n : ℕ) (a : ℝ) (ha : a>0) :
    (∫ x : ℝ in Set.Ioi 0, x^n * Real.exp (-(a*x))) =
      (Nat.factorial n : ℝ) / a^(Nat.succ n) := by
  simpa only [neg_mul, Nat.succ_eq_add_one] using real_gamma_integral n a ha

example (n : ℕ) (a : ℝ) (ha : a>0) :
    MeasureTheory.IntegrableOn (fun x : ℝ => x^n * Real.exp (-(a*x)))
      (Set.Ioi 0) := by
  simpa only [neg_mul] using real_gamma_integrable n a ha

#print axioms real_gamma_integral
#print axioms real_gamma_integrable

end GWINQualification
