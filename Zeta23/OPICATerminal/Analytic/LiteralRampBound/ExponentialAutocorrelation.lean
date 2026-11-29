/-
Released under Apache 2.0 as described in LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Zeta23.OPICATerminal.Analytic.LiteralRampBound.ExponentialTest

noncomputable section

namespace Zeta23.OPICATerminal.LiteralRampBound

open MeasureTheory Set
open scoped Interval

/-- The exponential truncated to the closed logarithmic window. -/
def truncatedRampExponential (x t : ℝ) : ℝ :=
  (Icc 0 (Real.log x)).indicator (fun s => Real.exp (-s / 2)) t

/-- The overlap of the two translates gives the exact support of their product. -/
theorem truncatedRampExponential_mul_shift (x u t : ℝ) :
    truncatedRampExponential x t * truncatedRampExponential x (t - u) =
      (Icc (max 0 u) (min (Real.log x) (Real.log x + u))).indicator
        (fun s => Real.exp (-s + u / 2)) t := by
  classical
  have hmem :
      t ∈ Icc (max 0 u) (min (Real.log x) (Real.log x + u)) ↔
        t ∈ Icc 0 (Real.log x) ∧ t - u ∈ Icc 0 (Real.log x) := by
    simp only [mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩⟩
      exact ⟨⟨h₀, h₂⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h₀, h₂⟩, ⟨h₁, h₃⟩⟩
      exact ⟨⟨h₀, by linarith⟩, ⟨h₂, by linarith⟩⟩
  by_cases ht : t ∈ Icc 0 (Real.log x)
  · by_cases hshift : t - u ∈ Icc 0 (Real.log x)
    · rw [truncatedRampExponential, truncatedRampExponential, indicator_of_mem ht,
        indicator_of_mem hshift, indicator_of_mem (hmem.mpr ⟨ht, hshift⟩), ← Real.exp_add]
      congr 1
      ring
    · have hout : t ∉ Icc (max 0 u) (min (Real.log x) (Real.log x + u)) :=
        fun h => hshift (hmem.mp h).2
      simp [truncatedRampExponential, hshift, hout]
  · have hout : t ∉ Icc (max 0 u) (min (Real.log x) (Real.log x + u)) :=
      fun h => ht (hmem.mp h).1
    simp [truncatedRampExponential, ht, hout]

/-- The autocorrelation integral exists for every shift, including shifts
outside the overlap of the truncated windows. -/
theorem truncatedRampExponential_autocorrelation_integrable (x u : ℝ) :
    Integrable (fun t => truncatedRampExponential x t * truncatedRampExponential x (t - u)) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-t + u / 2)) := by fun_prop
  exact (hc.integrableOn_Icc.integrable_indicator measurableSet_Icc).congr
    (Filter.Eventually.of_forall fun t => (truncatedRampExponential_mul_shift x u t).symm)

private theorem integral_exp_overlap {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    (∫ t in Icc a b, Real.exp (-t + u / 2)) =
      Real.exp (-a + u / 2) - Real.exp (-b + u / 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hneg : (∫ t in a..b, Real.exp (-t)) = Real.exp (-a) - Real.exp (-b) := by
    rw [intervalIntegral.integral_comp_neg, integral_exp]
  calc
    (∫ t in a..b, Real.exp (-t + u / 2)) =
        ∫ t in a..b, Real.exp (-t) * Real.exp (u / 2) := by
          apply intervalIntegral.integral_congr
          intro t _
          exact Real.exp_add _ _
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, hneg, sub_mul, ← Real.exp_add, ← Real.exp_add]

/-- The compact exponential Weil test is half the autocorrelation of the
truncated exponential. The real integral is cast to the test's complex codomain. -/
theorem exponentialRampTest_eq_half_autocorrelation {x : ℝ} (hx : 2 ≤ x) (u : ℝ) :
    exponentialRampTest x u =
      (((∫ t : ℝ, truncatedRampExponential x t * truncatedRampExponential x (t - u)) / 2 : ℝ) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hbracket :
      Real.exp (-|u| / 2) - x⁻¹ * Real.exp (|u| / 2) =
        Real.exp (-|u| / 2) - Real.exp (-Real.log x + |u| / 2) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hx0]
  unfold exponentialRampTest
  rw [hbracket, integral_congr_ae <|
    Filter.Eventually.of_forall (truncatedRampExponential_mul_shift x u),
    integral_indicator measurableSet_Icc]
  by_cases h : |u| ≤ Real.log x
  · have hab : max 0 u ≤ min (Real.log x) (Real.log x + u) := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp h
      apply le_min <;> apply max_le <;> linarith
    have hcompare : -Real.log x + |u| / 2 ≤ -|u| / 2 := by linarith
    rw [max_eq_left (sub_nonneg.mpr (Real.exp_le_exp.mpr hcompare)),
      integral_exp_overlap hab]
    by_cases hu : 0 ≤ u
    · have huL : Real.log x ≤ Real.log x + u := by linarith
      rw [max_eq_right hu, min_eq_left huL, abs_of_nonneg hu]
      rw [show -u + u / 2 = -u / 2 by ring]
    · have hu' : u < 0 := lt_of_not_ge hu
      have huL : Real.log x + u ≤ Real.log x := by linarith
      rw [max_eq_left hu'.le, min_eq_right huL, abs_of_neg hu']
      rw [show -(0 : ℝ) + u / 2 = -(-u) / 2 by ring,
        show -(Real.log x + u) + u / 2 = -Real.log x + (-u) / 2 by ring]
  · have hlt : Real.log x < |u| := lt_of_not_ge h
    have hab : min (Real.log x) (Real.log x + u) < max 0 u := by
      by_cases hu : 0 ≤ u
      · rw [abs_of_nonneg hu] at hlt
        exact lt_of_le_of_lt (min_le_left _ _) (hlt.trans_le (le_max_right _ _))
      · rw [abs_of_neg (lt_of_not_ge hu)] at hlt
        exact lt_of_le_of_lt (min_le_right _ _)
          ((by linarith : Real.log x + u < 0).trans_le (le_max_left _ _))
    have hcompare : -|u| / 2 ≤ -Real.log x + |u| / 2 := by linarith
    rw [max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr hcompare)),
      Icc_eq_empty hab.not_ge, setIntegral_empty]

end Zeta23.OPICATerminal.LiteralRampBound
