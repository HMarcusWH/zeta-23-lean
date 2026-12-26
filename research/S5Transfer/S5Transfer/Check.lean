import S5Transfer.CheckMoments
import S5Transfer.Closed
import S5Transfer.MomentLink

/-! Independent expected statements. The native suppliers have no premises.
The separate moment theorem still requires the analytic expansion. -/

namespace Zeta23.S5Transfer

open Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Native.S5.Moments

example : RiemannHypothesis := tensor_rh
example : S5Abs 1 := absolute
example : S5Contract 1 0 := contraction
example : ∃ j : ℕ, 1 ≤ j ∧ S5Abs j := absolute_supplier
example : ∃ j : ℕ, 1 ≤ j ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ S5Contract j θ :=
  contraction_supplier

example : ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ X : ℝ,
    B ≤ X ∧ admissibleX X ∧ longStandard 1 X ≤ X ^ ε := absolute

example : ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ X : ℝ,
    B ≤ X ∧ admissibleX X ∧ Real.log (1 + longStandard 1 X) / Real.log X ≤ ε := by
  intro ε hε B
  simpa only [zero_mul, zero_add] using contraction ε hε B

theorem final_moments_of_expansion (h : Expansion) : Equation10 :=
  native_equation10_of_expansion tensor_rh h

#print axioms Zeta23.S5Transfer.tensor_rh
#print axioms Zeta23.S5Transfer.displacement_eq_zero
#print axioms Zeta23.S5Transfer.order_one_bound
#print axioms Zeta23.S5Transfer.absolute
#print axioms Zeta23.S5Transfer.contraction
#print axioms Zeta23.S5Transfer.absolute_supplier
#print axioms Zeta23.S5Transfer.contraction_supplier
#print axioms Zeta23.S5Transfer.final_moments_of_expansion

end Zeta23.S5Transfer
