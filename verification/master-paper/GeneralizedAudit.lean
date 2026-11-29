import RouteAudit
import Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergyWindow
import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
import Zeta23.OPICATerminal.Analytic.Weighted.RegionalDisplacement
import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedArithmeticUpper
import Zeta23.OPICATerminal.Analytic.LiteralRampBound.ExponentialAutocorrelation
import Zeta23.RHReference.NativeDirect.GeneralizedRateTransfer
import Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
import Zeta23.OPICATerminal.Analytic.Weighted.WeightedEnergyInvariant
import Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergySharpness
import Zeta23.RHReference.NativeDirect.GeneralizedWindowSupply

/-! Complete declaration-closure audits for the generalized manuscript roots. -/

set_option autoImplicit false

open Lean
open NativeThreeProofAudit

namespace MasterPaperAudit

-- These are declaration names, so an intentionally unimported name still
-- participates in the refusal policy if it later enters a proof closure.
private def earlierClosures : List Name :=
  [`Zeta23Arithmetic.Principal.principal_fixed_strip,
   `Zeta23Arithmetic.Principal.zeta_ne_zero_of_principal_weighted_upper,
   `entireL_ne_zero_of_primeError_le,
   `IsPolar.landau,
   `Zeta23.RHReference.native_literal_ramp_fixed_gap_transfer,
   `Zeta23.RHReference.literalRamp_fixed_gap_transfer,
   `Zeta23.RHReference.rightLinePerron_eq_native_sum,
   `Zeta23.RHReference.compact_literal_eventual_upper,
   `Zeta23.RHReference.compact_literal_windows,
   `Zeta23.OPICATerminal.later_window_energy_weighted_le_one,
   `Zeta23.OPICATerminal.shifted_windowHypU_of_cofinal_energy,
   `Zeta23.OPICATerminal.Weighted.eventual_weighted_energy_growth_of_right_zero,
   `Zeta23.OPICATerminal.Weighted.exists_weighted_energy_growth,
   `Zeta23.OPICATerminal.Weighted.weightedEnergy_eventual_upper,
   `Zeta23.RHReference.displacement_le_of_all_weighted_cofinal_upper,
   `Zeta23.RHReference.NativeDirect.literal_ramp_cube_le_weighted_energy,
   `Zeta23.RHReference.NativeDirect.native_literal_windows,
   `Zeta23.RHReference.NativeDirect.native_literal_energy_subpower,
   `Zeta23.RHReference.c1_of_direct_windows,
   `Zeta23.RHReference.generated_pair_excludes_c1,
   `Zeta23.RHReference.riemannHypothesis_of_direct_windows,
   `Zeta23.RHReference.riemannHypothesis_of_direct_windows_via_displacement,
   `Zeta23.RHReference.riemannHypothesis_native_direct_windows,
   `Zeta23.RHReference.riemannHypothesis_native_direct_displacement,
   `Zeta23.RHReference.riemannHypothesis_native_weighted_displacement]

private def arithmeticUpper : List Name :=
  [`Zeta23Arithmetic.Principal.principal_weighted_upper, `eventually_primeError_le_rpow,
   `Zeta23.OPICATerminal.Weighted.weightedRamp_eventual_upper,
   `Zeta23.OPICATerminal.Weighted.generalWeightedEnergy_eventual_upper]

private def root (name moduleName : Name) (required : List Name) (arithmetic upper : Bool) : Root :=
  { name, moduleName, required, arithmetic
    forbidden := earlierClosures ++ if upper then [] else arithmeticUpper }

def roots : List Root := [
  root `Zeta23.OPICATerminal.generalPositiveWindowEnergy_quadratic
    `Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergyWindow
    [`Zeta23.OPICATerminal.generalPositiveWindowEnergy] false false,
  root `Zeta23.OPICATerminal.general_positive_energy_window_one
    `Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergyWindow
    [`Zeta23.OPICATerminal.generalPositiveWindowEnergy] false false,
  root `Zeta23.OPICATerminal.general_positive_energy_window_holder
    `Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergyWindow
    [`Zeta23.OPICATerminal.generalPositiveWindowEnergy] false false,
  root `Zeta23.OPICATerminal.shifted_windowHypU_of_cofinal_general_energy
    `Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergyWindow
    [`Zeta23.OPICATerminal.general_positive_energy_window_one,
      `Zeta23.OPICATerminal.general_positive_energy_window_holder] false false,
  root `Zeta23.OPICATerminal.Weighted.eventual_general_weighted_energy_growth_of_right_zero
    `Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
    [`Deduction.landau_window,
      `Zeta23.OPICATerminal.Weighted.weighted_shifted_poleData,
      `Zeta23.OPICATerminal.Weighted.weightedResidue_ne_zero_at_actual_zero,
      `Zeta23.OPICATerminal.Weighted.generalWeightedEnergy,
      `Zeta23.OPICATerminal.shifted_windowHypU_of_cofinal_general_energy] true false,
  root `Zeta23.OPICATerminal.Weighted.exists_fixed_twist_general_weighted_energy_growth_of_right_zero
    `Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
    [`Zeta23.OPICATerminal.Weighted.exists_allowed_twistsAvoid,
      `Zeta23.OPICATerminal.Weighted.eventual_general_weighted_energy_growth_of_right_zero] true false,
  root `Zeta23.OPICATerminal.Weighted.exists_general_weighted_energy_growth
    `Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
    [`Zeta23.OPICATerminal.exists_right_zero_of_lt_displacement,
      `Zeta23.OPICATerminal.Weighted.eventual_general_weighted_energy_growth_of_right_zero] true false,
  root `Zeta23.OPICATerminal.Weighted.displacement_le_of_all_cofinal_general_weighted_upper
    `Zeta23.OPICATerminal.Analytic.Weighted.RegionalDisplacement
    [`Zeta23.OPICATerminal.Weighted.exists_general_weighted_energy_growth] true false,
  root `Zeta23.OPICATerminal.Weighted.regional_abs_re_sub_half_le_of_cofinal_general_weighted_upper
    `Zeta23.OPICATerminal.Analytic.Weighted.RegionalDisplacement
    [`Zeta23.OPICATerminal.Weighted.eventual_general_weighted_energy_growth_of_right_zero] true false,
  root `Zeta23.OPICATerminal.Weighted.exists_one_allowed_prime_growth_on_finite_zero_population
    `Zeta23.OPICATerminal.Analytic.Weighted.RegionalDisplacement
    [`Zeta23.OPICATerminal.Weighted.exists_allowed_twistsAvoid,
      `Zeta23.OPICATerminal.Weighted.eventual_general_weighted_energy_growth_of_right_zero] true false,
  root `Zeta23.OPICATerminal.Weighted.displacement_eq_zero_of_general_weighted_upper_sequence
    `Zeta23.OPICATerminal.Analytic.Weighted.RegionalDisplacement
    [`Zeta23.OPICATerminal.Weighted.displacement_le_of_all_cofinal_general_weighted_upper] true false,
  root `Zeta23.OPICATerminal.Weighted.general_positive_energy_le_of_pointwise_upper
    `Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedArithmeticUpper
    [`Zeta23.OPICATerminal.generalPositiveWindowEnergy] false false,
  root `Zeta23.OPICATerminal.Weighted.generalWeightedEnergy_eventual_upper
    `Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedArithmeticUpper
    [`Zeta23.OPICATerminal.Weighted.general_positive_energy_le_of_pointwise_upper,
      `Zeta23.OPICATerminal.Weighted.weightedRamp_eventual_upper] true true,
  root `Zeta23.OPICATerminal.LiteralRampBound.exponentialRampTest_eq_half_autocorrelation
    `Zeta23.OPICATerminal.Analytic.LiteralRampBound.ExponentialAutocorrelation
    [`Zeta23.OPICATerminal.LiteralRampBound.exponentialRampTest,
      `Zeta23.OPICATerminal.LiteralRampBound.truncatedRampExponential] false false,
  root `Zeta23.RHReference.NativeDirect.eventually_displacement_power_bound
    `Zeta23.RHReference.NativeDirect.GeneralizedRateTransfer
    [] false false,
  root `Zeta23.RHReference.NativeDirect.cofinal_abs_upper_windows_of_rate_transfer
    `Zeta23.RHReference.NativeDirect.GeneralizedRateTransfer
    [`Zeta23.RHReference.NativeDirect.abs_upper_on_power_window_of_rate_transfer] false false,
  root `Zeta23.RHReference.NativeDirect.exists_eventually_literal_rate_transfer
    `Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
    [`Zeta23.OPICATerminal.Weighted.exists_general_weighted_energy_growth,
      `Zeta23.OPICATerminal.LiteralRampBound.literal_ramp_abs_le_displacement,
      `Zeta23.RHReference.NativeDirect.exists_eventually_abs_rate_transfer] true false,
  root `Zeta23.OPICATerminal.Weighted.generalWeightedEnergy_two_three_halves
    `Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
    [`Zeta23.OPICATerminal.Weighted.generalWeightedEnergy,
      `Zeta23.OPICATerminal.generalPositiveWindowEnergy_quadratic] true false,
  root `Zeta23.RHReference.NativeDirect.exists_eventually_literal_power_le_weighted_energy
    `Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
    [`Zeta23.RHReference.NativeDirect.exists_eventually_literal_abs_rate_transfer,
      `Zeta23.RHReference.NativeDirect.abs_power_le_of_abs_rate_transfer] true false,
  root `Zeta23.RHReference.NativeDirect.literal_ramp_cube_le_weighted_energy_via_general_rate_transfer
    `Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
    [`Zeta23.RHReference.NativeDirect.exists_eventually_literal_power_le_weighted_energy,
      `Zeta23.OPICATerminal.Weighted.generalWeightedEnergy_two_three_halves] true false,
  root `Zeta23.RHReference.NativeDirect.literal_abs_upper_on_weighted_power_window_of_rate_transfer
    `Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
    [`Zeta23.RHReference.NativeDirect.abs_upper_on_power_window_of_rate_transfer] true false,
  root `Zeta23.RHReference.NativeDirect.cofinal_literal_abs_upper_windows_of_weighted_rate_transfer
    `Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
    [`Zeta23.RHReference.NativeDirect.cofinal_abs_upper_windows_of_rate_transfer,
      `Zeta23.OPICATerminal.Weighted.generalWeightedEnergy] true false,
  root `Zeta23.OPICATerminal.Weighted.coe_displacement_mul_le_weightedEnergyGrowthInvariant
    `Zeta23.OPICATerminal.Analytic.Weighted.WeightedEnergyInvariant
    [`Zeta23.OPICATerminal.Weighted.weightedEnergyGrowthInvariant,
      `Zeta23.OPICATerminal.Weighted.exists_general_weighted_energy_growth] true false,
  root `Zeta23.OPICATerminal.generalPositiveWindowEnergy_power_model
    `Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergySharpness
    [`Zeta23.OPICATerminal.generalPositiveWindowEnergy] false false,
  root `Zeta23.RHReference.NativeDirect.generalizedNativeLiteralWindows
    `Zeta23.RHReference.NativeDirect.GeneralizedWindowSupply
    [`Zeta23.OPICATerminal.Weighted.generalWeightedEnergy_eventual_upper,
      `Zeta23.RHReference.NativeDirect.exists_eventually_literal_abs_rate_transfer,
      `Zeta23.RHReference.NativeDirect.cofinal_literal_abs_upper_windows_of_weighted_rate_transfer] true true,
  root `Zeta23.RHReference.NativeDirect.exists_fixed_twist_eventually_literal_rate_transfer
    `Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
    [`Zeta23.OPICATerminal.exists_right_zero_of_lt_displacement,
      `Zeta23.OPICATerminal.Weighted.exists_fixed_twist_general_weighted_energy_growth_of_right_zero,
      `Zeta23.OPICATerminal.LiteralRampBound.literal_ramp_abs_le_displacement,
      `Zeta23.RHReference.NativeDirect.displacement_power_le_of_growth_at] true false,
  root `Zeta23.RHReference.NativeDirect.exists_uniform_literal_rate_transfer_constant
    `Zeta23.RHReference.NativeDirect.GeneralizedLiteralRateTransfer
    [`Zeta23.OPICATerminal.Weighted.exists_general_weighted_energy_growth,
      `Zeta23.OPICATerminal.LiteralRampBound.literal_ramp_abs_le_displacement,
      `Zeta23.RHReference.NativeDirect.exists_eventually_abs_rate_transfer] true false]

end MasterPaperAudit

set_option maxHeartbeats 0 in
run_cmd
  for root in MasterPaperAudit.roots do
    NativeThreeProofAudit.audit root
