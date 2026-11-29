import RouteAudit

/-! Verified root identities and allowed proof routes. The caller supplies the
imports for one lane, so the native spectral and displacement terminals can each
be built and audited in isolation. -/

open Lean Elab Command

namespace NativeThreeProofAudit

private def stripAndPerron : List Name :=
  [`Zeta23Arithmetic.Principal.principal_fixed_strip,
   `Zeta23Arithmetic.Principal.zeta_ne_zero_of_principal_weighted_upper,
   `entireL_ne_zero_of_primeError_le, `IsPolar.landau,
   `Zeta23.RHReference.native_literal_ramp_fixed_gap_transfer,
   `Zeta23.RHReference.literalRamp_fixed_gap_transfer,
   `Zeta23.RHReference.rightLinePerron_eq_native_sum,
   `Zeta23.RHReference.compact_literal_eventual_upper,
   `Zeta23.RHReference.compact_literal_windows,
   `Zeta23.RHReference.riemannHypothesis_compact_literal_ramp_candidate,
   `Zeta23.RHReference.riemannHypothesis_compact_windows,
   `Zeta23.RHReference.riemannHypothesis_compact_displacement]

private def weightedUpper : List Name :=
  [`Zeta23.OPICATerminal.Weighted.weightedEnergy_eventual_upper,
   `Zeta23.OPICATerminal.Weighted.weightedRamp_eventual_upper,
   `Zeta23Arithmetic.Principal.principal_weighted_upper, `eventually_primeError_le_rpow]

private def spectral : List Name :=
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

private def directDisplacement : List Name :=
  [`Zeta23.RHReference.displacement_le_of_cofinal_energy_upper,
   `Zeta23.RHReference.displacement_le_of_cofinal_literal_windows,
   `Zeta23.RHReference.displacement_eq_zero_of_direct_windows,
   `Zeta23.RHReference.riemannHypothesis_of_direct_windows_via_displacement]

private def priorSupplier : List Name :=
  [`Zeta23.RHReference.DirectArithmeticWindowSupply, `OPICAExtractionR1.NativeEnergySubpower,
   `Zeta23.RHReference.NativeDirect.native_literal_windows,
   `Zeta23.RHReference.NativeDirect.native_literal_energy_subpower]

private def growthRoot : Root :=
  { name := `Zeta23.OPICATerminal.Weighted.exists_weighted_energy_growth
    moduleName := `Zeta23.OPICATerminal.Analytic.Weighted.WeightedGrowth
    required := [`Deduction.landau_window, `Zeta23.OPICATerminal.exists_right_zero_of_lt_displacement,
      `Zeta23.OPICATerminal.shifted_windowHypU_of_cofinal_energy,
      `Zeta23.OPICATerminal.Weighted.weighted_shifted_poleData,
      `Zeta23.OPICATerminal.Weighted.shifted_poleData_of_isPolar,
      `Zeta23.OPICATerminal.Weighted.weightedResidue_ne_zero_at_actual_zero,
      `Zeta23.OPICATerminal.Weighted.isPolar_weighted_primeError,
      `exists_entireL_quadTwist_ne_zero, `primeError]
    direct := [`Zeta23.OPICATerminal.Weighted.eventual_weighted_energy_growth_of_right_zero,
      `Zeta23.OPICATerminal.Weighted.exists_allowed_twistsAvoid]
    forbidden := stripAndPerron ++ weightedUpper ++ spectral ++ directDisplacement ++ priorSupplier
    arithmetic := true }

private def upperRoot : Root :=
  { name := `Zeta23.OPICATerminal.Weighted.weightedEnergy_eventual_upper
    moduleName := `Zeta23.OPICATerminal.Analytic.Weighted.WeightedArithmeticUpper
    required := [`Zeta23Arithmetic.Principal.principal_weighted_upper, `eventually_primeError_le_rpow,
      `OPICAExtractionR1.window_energy_bound, `primeError]
    direct := [`Zeta23.OPICATerminal.Weighted.weightedRamp_eventual_upper,
      `OPICAExtractionR1.window_energy_bound]
    forbidden := stripAndPerron ++ spectral ++ directDisplacement ++ priorSupplier ++
      [`Zeta23.OPICATerminal.Weighted.exists_weighted_energy_growth,
       `Zeta23.OPICATerminal.LiteralRampBound.literal_ramp_abs_le_displacement]
    arithmetic := true }

private def literalBoundRoot : Root :=
  { name := `Zeta23.OPICATerminal.LiteralRampBound.literal_ramp_abs_le_displacement
    moduleName := `Zeta23.OPICATerminal.Analytic.LiteralRampBound.DisplacementBound
    required := [`Zeta23.WeilEF.EF_lit_zetaZeroConfig, `Zeta23.WeilEF.zero_sum_inv_sq,
      `Zeta23.EF.gamma_term, `Zeta23.EF.abs_mu_le_of_gammaFacts,
      `Deduction.mellin_Gchi_modOne, `Zeta23.OPICATerminal.displacement_bound,
      `Zeta23.OPICARound6.PrimeDeficit.literalG,
      `Zeta23.OPICATerminal.LiteralRampBound.exponentialRampTest_prime_sum,
      `Zeta23.OPICATerminal.LiteralRampBound.exponentialRampTest_pole_sum,
      `Zeta23.OPICATerminal.LiteralRampBound.EF_lit_of_continuous_compact_with_dominators]
    direct := [`Zeta23.OPICATerminal.LiteralRampBound.literalG_div_eq_exponentialEF,
      `Zeta23.OPICATerminal.LiteralRampBound.literalRamp_exact_center_cancel,
      `Zeta23.OPICATerminal.LiteralRampBound.zeroTestSum_sub_limit_le,
      `Zeta23.OPICATerminal.LiteralRampBound.archTestIntegral_sub_limit_le]
    forbidden := stripAndPerron ++ weightedUpper ++ spectral ++ directDisplacement ++ priorSupplier }

private def transferRoot : Root :=
  { name := `Zeta23.RHReference.NativeDirect.literal_ramp_cube_le_weighted_energy
    moduleName := `Zeta23.RHReference.NativeDirect.RateTransfer
    required := [`Zeta23.OPICATerminal.displacement,
      `Zeta23.OPICATerminal.Weighted.weightedEnergy,
      `Zeta23.OPICARound6.PrimeDeficit.literalG]
    direct := [growthRoot.name, literalBoundRoot.name]
    forbidden := stripAndPerron ++ weightedUpper ++ spectral ++ directDisplacement ++ priorSupplier
    arithmetic := true }

private def absoluteUpperRoot : Root :=
  { name := `Zeta23.RHReference.NativeDirect.native_literal_eventual_abs_upper
    moduleName := `Zeta23.RHReference.NativeDirect.WindowSupply
    direct := [transferRoot.name, upperRoot.name]
    forbidden := stripAndPerron ++ spectral ++ directDisplacement ++ priorSupplier
    arithmetic := true }

private def supplierRoot : Root :=
  { name := `Zeta23.RHReference.NativeDirect.native_literal_windows
    moduleName := `Zeta23.RHReference.NativeDirect.WindowSupply
    required := [transferRoot.name, upperRoot.name, absoluteUpperRoot.name]
    direct := [`Zeta23.RHReference.NativeDirect.native_literal_eventual_upper,
      `Zeta23.RHReference.cofinal_literal_windows_of_eventual_upper_one]
    forbidden := stripAndPerron ++ spectral ++ directDisplacement
    arithmetic := true }

private def energyRoot : Root :=
  { name := `Zeta23.RHReference.NativeDirect.native_literal_energy_subpower
    moduleName := `Zeta23.RHReference.NativeDirect.WindowSupply
    required := [`Zeta23.RHReference.cofinal_energy_upper_of_windows,
      `Zeta23.OPICARound6.PrimeDeficit.literalGEnergy]
    direct := [supplierRoot.name, `Zeta23.RHReference.NativeDirect.nativeEnergySubpower_of_direct_windows]
    forbidden := stripAndPerron ++ spectral ++ directDisplacement
    arithmetic := true }

private def p2Root : Root :=
  { name := `Zeta23.RHReference.riemannHypothesis_native_direct_windows
    moduleName := `Zeta23.RHReference.NativeDirectWindowAdapter
    required := spectral.filter (· !=
        `Zeta23.OPICARound4.ArithmeticFrontier.riemannHypothesis_of_cofinal_moment_slice_bounds)
    direct := [supplierRoot.name, `Zeta23.RHReference.riemannHypothesis_of_direct_windows]
    forbidden := stripAndPerron ++ directDisplacement ++
      [`Zeta23.RHReference.riemannHypothesis_native_direct_displacement,
       `Zeta23.OPICARound4.ArithmeticFrontier.riemannHypothesis_of_cofinal_moment_slice_bounds]
    exactRH := true
    arithmetic := true }

private def p3Root : Root :=
  { name := `Zeta23.RHReference.riemannHypothesis_native_direct_displacement
    moduleName := `Zeta23.RHReference.NativeDirectDisplacementAdapter
    required := directDisplacement ++ [`Zeta23.OPICATerminal.eventual_literalGEnergy_ge_rpow,
      `Zeta23.OPICATerminal.eventual_energy_growth_of_right_zero, `Deduction.landau_window,
      `Deduction.poleData, `Zeta23.OPICATerminal.displacement_bound,
      `Zeta23.ExceptionalZero.isNontrivialZero_of_mathlib_nontrivialZero]
    direct := [supplierRoot.name, `Zeta23.RHReference.riemannHypothesis_of_direct_windows_via_displacement]
    forbidden := stripAndPerron ++ spectral ++ [p2Root.name]
    exactRH := true
    arithmetic := true }

private def d3GrowthRoot : Root :=
  { name := `Zeta23.RHReference.displacement_le_of_all_weighted_cofinal_upper
    moduleName := `Zeta23.RHReference.NativeWeightedDisplacementAdapter
    direct := [growthRoot.name]
    forbidden := stripAndPerron ++ weightedUpper ++ spectral ++ directDisplacement ++ priorSupplier
    arithmetic := true }

private def d3Root : Root :=
  { name := `Zeta23.RHReference.riemannHypothesis_native_weighted_displacement
    moduleName := `Zeta23.RHReference.NativeWeightedDisplacementAdapter
    required := [`Zeta23.ExceptionalZero.isNontrivialZero_of_mathlib_nontrivialZero, growthRoot.name]
    direct := [d3GrowthRoot.name, upperRoot.name]
    forbidden := stripAndPerron ++ spectral ++ directDisplacement ++ priorSupplier ++
      [literalBoundRoot.name, transferRoot.name, p2Root.name, p3Root.name]
    exactRH := true
    arithmetic := true }

private def historicalP1 : Root :=
  { name := `Zeta23.RHReference.riemannHypothesis_compact_literal_ramp_candidate
    moduleName := `Zeta23.RHReference.CompactEnergyAdapter
    required := [`Zeta23Arithmetic.Principal.principal_fixed_strip, `eventually_primeError_le_rpow,
      `Zeta23.RHReference.literalRamp_fixed_gap_transfer,
      `Zeta23.RHReference.riemannHypothesis_of_c1_through_generated_pair,
      `Zeta23.RHReference.generated_pair_excludes_c1]
    forbidden := [supplierRoot.name, transferRoot.name, p2Root.name, p3Root.name, d3Root.name]
    exactRH := true
    arithmetic := true
    preserved := true }

private def fallbackRoot (spectralRoute : Bool) : Root :=
  { name := if spectralRoute then `Zeta23.RHReference.riemannHypothesis_compact_windows
      else `Zeta23.RHReference.riemannHypothesis_compact_displacement
    moduleName := if spectralRoute then `Zeta23.RHReference.CompactWindowAdapter
      else `Zeta23.RHReference.CompactDisplacementAdapter
    required := [`Zeta23Arithmetic.Principal.principal_fixed_strip,
      `Zeta23.RHReference.literalRamp_fixed_gap_transfer] ++
      if spectralRoute then [`Zeta23.RHReference.riemannHypothesis_of_c1_through_generated_pair]
      else directDisplacement
    direct := [`Zeta23.RHReference.compact_literal_windows,
      if spectralRoute then `Zeta23.RHReference.riemannHypothesis_of_direct_windows
      else `Zeta23.RHReference.riemannHypothesis_of_direct_windows_via_displacement]
    forbidden := [historicalP1.name, supplierRoot.name, transferRoot.name,
      p2Root.name, p3Root.name, d3Root.name] ++ if spectralRoute then directDisplacement else spectral
    exactRH := true
    arithmetic := true
    preserved := true }

def runLane (lane : String) : CommandElabM Unit := do
  let roots : List Root ← match lane with
    | "literal" => pure [growthRoot, upperRoot, literalBoundRoot, transferRoot,
        absoluteUpperRoot, supplierRoot, energyRoot]
    | "p2" => pure [p2Root]
    | "p3" => pure [p3Root]
    | "weighted" => pure [d3GrowthRoot, d3Root]
    | "p1" => pure [historicalP1]
    | "f2" => pure [fallbackRoot true]
    | "f3" => pure [fallbackRoot false]
    | "preserved" => pure [historicalP1, fallbackRoot true, fallbackRoot false]
    | _ => throwError "unknown native three-proof audit lane {lane}"
  for root in roots do
    audit root

end NativeThreeProofAudit

