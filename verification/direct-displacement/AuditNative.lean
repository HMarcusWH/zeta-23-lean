import Zeta23.RHReference.DirectDisplacementClosure
import Zeta23WindowArithmetic.PrincipalNormalization
import DirectWindowAudit.Core

/-! Exact declaration-route checks. Imported modules are not proof edges. -/

open Lean Elab Command DirectWindowAudit

set_option maxHeartbeats 0 in
run_cmd
  let forbidden : List Name :=
    [`Zeta23.RHReference.cofinal_normalized_energy_of_power_upper,
     `Zeta23.RHReference.c1_of_cofinal_normalized_energy,
     `Zeta23.RHReference.c1_of_direct_windows,
     `Zeta23.RHReference.riemannHypothesis_of_direct_windows,
     `Zeta23.RHReference.riemannHypothesis_direct_arithmetic_windows,
     `Zeta23.RHReference.riemannHypothesis_of_c1_through_generated_pair,
     `Zeta23.RHReference.generated_pair_excludes_c1,
     `Zeta23.RHReference.generated_pair_eventually_refutes_slice_bounds,
     `Zeta23.OPICATerminal.BothParityPowerComparison,
     `Zeta23.OPICATerminal.bothParityPowerComparison_proved,
     `Zeta23.ExceptionalZero.GeneratedStep123CompleteOutput,
     `Zeta23.ExceptionalZero.exists_generatedStep123CompleteOutput,
     `Zeta23.OPICARound4.ArithmeticFrontier.CofinalMomentSliceVanishingErrorBounds,
     `Zeta23.OPICARound4.ArithmeticFrontier.riemannHypothesis_of_cofinal_moment_slice_bounds,
     `Zeta23.RHReference.riemannHypothesis_compact_literal_ramp_candidate]
  audit ``Zeta23WindowArithmetic.principal_level_gm_eq_Gz .supplier
    [``Zeta23WindowArithmetic.principal_level_kept]
    []

  audit ``Zeta23.RHReference.displacement_le_of_cofinal_energy_upper .native
    [``Zeta23.OPICATerminal.eventual_literalGEnergy_ge_rpow,
     ``Zeta23.OPICATerminal.eventual_energy_growth_of_right_zero,
     ``Deduction.landau_window,
     ``Deduction.poleData]
    [``Zeta23.OPICATerminal.eventual_literalGEnergy_ge_rpow]
    (forbidden := forbidden)

  audit ``Zeta23.RHReference.displacement_le_of_cofinal_literal_windows .native
    [``Zeta23.RHReference.displacement_le_of_cofinal_energy_upper,
     ``Zeta23.RHReference.literal_energy_le_of_window,
     ``Zeta23.RHReference.cofinal_energy_upper_of_windows,
     ``Zeta23.OPICATerminal.eventual_literalGEnergy_ge_rpow,
     ``Zeta23.OPICATerminal.eventual_energy_growth_of_right_zero,
     ``Deduction.landau_window,
     ``Deduction.poleData]
    [``Zeta23.RHReference.displacement_le_of_cofinal_energy_upper,
     ``Zeta23.RHReference.cofinal_energy_upper_of_windows]
    (forbidden := forbidden)

  audit ``Zeta23.RHReference.displacement_eq_zero_of_direct_windows .native
    [``Zeta23.RHReference.displacement_le_of_cofinal_energy_upper,
     ``Zeta23.RHReference.displacement_le_of_cofinal_literal_windows,
     ``Zeta23.OPICATerminal.displacement_nonneg,
     ``Zeta23.RHReference.literal_energy_le_of_window,
     ``Zeta23.RHReference.cofinal_energy_upper_of_windows,
     ``Zeta23.OPICATerminal.eventual_literalGEnergy_ge_rpow,
     ``Zeta23.OPICATerminal.eventual_energy_growth_of_right_zero,
     ``Deduction.landau_window,
     ``Deduction.poleData]
    [``Zeta23.RHReference.displacement_le_of_cofinal_literal_windows,
     ``Zeta23.OPICATerminal.displacement_nonneg]
    (forbidden := forbidden)

  audit ``Zeta23.RHReference.riemannHypothesis_of_direct_windows_via_displacement .native
    [``Zeta23.RHReference.displacement_le_of_cofinal_energy_upper,
     ``Zeta23.RHReference.displacement_le_of_cofinal_literal_windows,
     ``Zeta23.RHReference.displacement_eq_zero_of_direct_windows,
     ``Zeta23.OPICATerminal.displacement_bound,
     ``Zeta23.ExceptionalZero.isNontrivialZero_of_mathlib_nontrivialZero,
     ``Zeta23.RHReference.literal_energy_le_of_window,
     ``Zeta23.RHReference.cofinal_energy_upper_of_windows,
     ``Zeta23.OPICATerminal.eventual_literalGEnergy_ge_rpow,
     ``Zeta23.OPICATerminal.eventual_energy_growth_of_right_zero,
     ``Deduction.landau_window,
     ``Deduction.poleData]
    [``Zeta23.RHReference.displacement_eq_zero_of_direct_windows,
     ``Zeta23.OPICATerminal.displacement_bound,
     ``Zeta23.ExceptionalZero.isNontrivialZero_of_mathlib_nontrivialZero]
    (forbidden := forbidden)
