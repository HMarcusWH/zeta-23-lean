import Zeta23.RHReference.CompactWindowAdapter
import Zeta23.RHReference.CompactDisplacementAdapter
import CompactWindowAudit.Core

open Lean Elab Command CompactWindowAudit
open Zeta23.RHReference Zeta23.OPICATerminal

set_option maxHeartbeats 0 in
run_cmd
  let arithmetic : List Name :=
    [``Zeta23Arithmetic.Principal.principal_fixed_strip,
     ``eventually_primeError_le_rpow, ``literalRamp_fixed_gap_transfer,
     ``rightLinePerron_eq_native_sum, ``fixedGap_native_literalG_power_bound,
     ``riemannZeta_fixedGap_vertical_logDerivative_bound,
     ``literalPerron_horizontal_decay_of_fixedGap]
  let spectral : List Name :=
    [`Zeta23.RHReference.cofinal_normalized_energy_of_power_upper,
     `Zeta23.RHReference.c1_of_cofinal_normalized_energy,
     `Zeta23.RHReference.c1_of_direct_windows,
     `Zeta23.RHReference.riemannHypothesis_of_direct_windows,
     `Zeta23.RHReference.riemannHypothesis_of_c1_through_generated_pair,
     `Zeta23.RHReference.generated_pair_excludes_c1,
     `Zeta23.RHReference.generated_pair_eventually_refutes_slice_bounds,
     `Zeta23.OPICATerminal.BothParityPowerComparison,
     `Zeta23.OPICATerminal.bothParityPowerComparison_proved,
     `Zeta23.ExceptionalZero.GeneratedStep123CompleteOutput,
     `Zeta23.ExceptionalZero.exists_generatedStep123CompleteOutput,
     `Zeta23.OPICARound4.ArithmeticFrontier.riemannHypothesis_of_cofinal_moment_slice_bounds,
     `Zeta23.OPICARound4.ArithmeticFrontier.CofinalMomentSliceVanishingErrorBounds]
  audit ``compact_literal_eventual_upper
    (arithmetic ++ [``eventual_literal_upper_one_of_eventual_upper])
    [``Zeta23Arithmetic.Principal.principal_fixed_strip,
     ``literalRamp_fixed_gap_transfer, ``eventual_literal_upper_one_of_eventual_upper]
    (forbidden := spectral)
  audit ``compact_literal_windows
    (arithmetic ++ [``compact_literal_eventual_upper,
      ``cofinal_literal_windows_of_eventual_upper_one])
    [``compact_literal_eventual_upper, ``cofinal_literal_windows_of_eventual_upper_one]
    (some ``DirectArithmeticWindowSupply)
    (forbidden := spectral)
  audit ``displacement_le_of_cofinal_energy_upper
    [``eventual_literalGEnergy_ge_rpow, ``eventual_energy_growth_of_right_zero,
     ``Deduction.landau_window, ``Deduction.poleData]
    [``eventual_literalGEnergy_ge_rpow]
    (forbidden := spectral ++ arithmetic ++ [``compact_literal_windows])
  audit ``riemannHypothesis_compact_windows
    (arithmetic ++ [``compact_literal_windows, ``literal_energy_le_of_window,
     ``cofinal_energy_upper_of_windows, ``cofinal_normalized_energy_of_power_upper,
     ``c1_of_cofinal_normalized_energy, ``c1_of_direct_windows,
     ``bothParityPowerComparison_proved, ``riemannHypothesis_of_c1_through_generated_pair,
     ``generated_pair_excludes_c1, ``generated_pair_eventually_refutes_slice_bounds])
    [``riemannHypothesis_of_direct_windows, ``compact_literal_windows]
    (some ``RiemannHypothesis)
  audit ``riemannHypothesis_compact_displacement
    (arithmetic ++ [``compact_literal_windows, ``displacement_le_of_cofinal_energy_upper,
     ``displacement_le_of_cofinal_literal_windows, ``displacement_eq_zero_of_direct_windows,
     ``riemannHypothesis_of_direct_windows_via_displacement, ``literal_energy_le_of_window,
     ``cofinal_energy_upper_of_windows, ``eventual_literalGEnergy_ge_rpow,
     ``eventual_energy_growth_of_right_zero, ``Deduction.landau_window,
     ``Deduction.poleData, ``displacement_bound,
     ``Zeta23.ExceptionalZero.isNontrivialZero_of_mathlib_nontrivialZero])
    [``riemannHypothesis_of_direct_windows_via_displacement, ``compact_literal_windows]
    (some ``RiemannHypothesis)
    (forbidden := spectral)
