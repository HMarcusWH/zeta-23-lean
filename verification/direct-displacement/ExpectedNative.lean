import Zeta23.RHReference.DirectDisplacementClosure

/-! Independent public surfaces for all four conditional declarations. -/

set_option autoImplicit false

open Zeta23.OPICATerminal Zeta23.RHReference

example {κ C : ℝ} (hκ : 0 ≤ κ)
    (hupper : CofinalWindowEnergyUpper κ C) :
    displacement ≤ κ / 3 :=
  displacement_le_of_cofinal_energy_upper hκ hupper

example {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    (hupper : CofinalLiteralWindowUpper t A) :
    displacement ≤ t :=
  displacement_le_of_cofinal_literal_windows ht hA hupper

example (hupper : DirectArithmeticWindowSupply) : displacement = 0 :=
  displacement_eq_zero_of_direct_windows hupper

example (hupper : DirectArithmeticWindowSupply) : RiemannHypothesis :=
  riemannHypothesis_of_direct_windows_via_displacement hupper

#print axioms Zeta23.RHReference.displacement_le_of_cofinal_energy_upper
#print axioms Zeta23.RHReference.displacement_le_of_cofinal_literal_windows
#print axioms Zeta23.RHReference.displacement_eq_zero_of_direct_windows
#print axioms Zeta23.RHReference.riemannHypothesis_of_direct_windows_via_displacement
