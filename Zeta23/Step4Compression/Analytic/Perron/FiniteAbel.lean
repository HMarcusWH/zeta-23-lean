module

public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The finite Perron weight as the integral of a right-continuous partial sum. -/

public section

namespace Zeta23.Step4Compression.Analytic.Perron

open Finset MeasureTheory

/-- Finite Abel summation for the kernel 1/n − 1/x. The sum starts at one, even
if the input has a nonzero coefficient at zero. At an integral x its endpoint
coefficient is multiplied by zero. -/
theorem finite_abel_perron (w : ℕ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, w n * (1 / (n : ℝ) - 1 / x)) =
      ∫ t in (1 : ℝ)..x, (∑ n ∈ Icc 1 ⌊t⌋₊, w n) / t ^ 2 := by
  let c (n : ℕ) := if n = 0 then 0 else w n
  let f (t : ℝ) := t⁻¹ - x⁻¹
  have hc : c 0 = 0 := by simp [c]
  have sum_padded (g : ℕ → ℝ) (m : ℕ) :
      ∑ n ∈ Icc 0 m, g n * c n = ∑ n ∈ Icc 1 m, g n * w n := by
    rw [Icc_eq_cons_Ioc (Nat.zero_le m), sum_cons, hc, mul_zero, zero_add]
    rw [show Ioc 0 m = Icc 1 m by ext k; simp; omega]
    exact sum_congr rfl fun n hn => by simp [c, Nat.ne_of_gt (mem_Icc.mp hn).1]
  have partial_sum (m : ℕ) : ∑ n ∈ Icc 0 m, c n = ∑ n ∈ Icc 1 m, w n := by
    simpa using sum_padded (fun _ => 1) m
  have deriv_f : deriv f = fun t => -(t ^ 2)⁻¹ := by
    funext t
    change deriv (fun u : ℝ => u⁻¹ - x⁻¹) t = _
    rw [deriv_sub_const, deriv_inv]
  have diff : ∀ t ∈ Set.Icc 1 x, DifferentiableAt ℝ f t := by
    intro t ht
    exact (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))).differentiableAt.sub_const _
  have int : IntegrableOn (deriv f) (Set.Icc 1 x) := by
    rw [deriv_f]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact ((continuousOn_id.pow 2).inv₀ (fun t ht =>
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)))).neg
  have h := sum_mul_eq_sub_integral_mul₀ c hc (f := f) x diff int
  rw [sum_padded, show f x = 0 by simp [f], zero_mul, zero_sub] at h
  simp_rw [deriv_f, partial_sum, neg_mul] at h
  rw [integral_neg, neg_neg] at h
  rw [intervalIntegral.integral_of_le hx]
  simpa only [f, one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using h

end Zeta23.Step4Compression.Analytic.Perron
