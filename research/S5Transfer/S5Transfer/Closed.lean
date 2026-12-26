import S5Transfer.OrderOne
import S5Transfer.Tensor

namespace Zeta23.S5Transfer

open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5

theorem displacement_eq_zero : Zeta23.OPICATerminal.displacement = 0 :=
  displacement_zero_iff_stock_rh.mpr tensor_rh

theorem order_one_bound :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ X : ℝ, admissibleX X →
      longStandard 1 X ≤ (K + C * (1 + Real.log X)) *
        (Real.log X - Real.log (firstScale X)) :=
  long_upper_of_zero_displacement displacement_eq_zero

theorem absolute : S5Abs 1 :=
  (suppliers_of_zero_displacement displacement_eq_zero 1 le_rfl).1

theorem contraction : S5Contract 1 0 :=
  (suppliers_of_zero_displacement displacement_eq_zero 1 le_rfl).2

theorem absolute_supplier : long_mobius_abs_supplier_independent_target :=
  ⟨1, le_rfl, absolute⟩

theorem contraction_supplier : long_mobius_contraction_supplier_independent_target :=
  ⟨1, le_rfl, 0, le_rfl, zero_lt_one, contraction⟩

end Zeta23.S5Transfer

#print axioms Zeta23.S5Transfer.displacement_eq_zero
#print axioms Zeta23.S5Transfer.order_one_bound
#print axioms Zeta23.S5Transfer.absolute
#print axioms Zeta23.S5Transfer.contraction
#print axioms Zeta23.S5Transfer.absolute_supplier
#print axioms Zeta23.S5Transfer.contraction_supplier
