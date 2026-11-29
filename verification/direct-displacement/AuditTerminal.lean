import Zeta23.RHReference.DirectDisplacementAdapter
import DirectWindowAudit.Core

/-! Full supplier and new consumer, with the stock closed terminal type. -/

open Lean Elab Command DirectWindowAudit
open Zeta23.RHReference

/- Independently pin the bridge's literal identity and complete real-window
surface, before applying the broader terminal-origin policy. -/
example (x : ℝ) :
    Formalism.Gz x = Zeta23.OPICARound6.PrimeDeficit.literalG x :=
  originalGz_eq_literalG x

example : ∀ t : ℝ, 0 < t → ∀ B : ℝ, ∃ Y : ℝ,
    max B 2 ≤ Y ∧
    ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
      Zeta23.OPICARound6.PrimeDeficit.literalG x ≤ x ^ (1 / 2 + t) := by
  simpa only [DirectArithmeticWindowSupply, CofinalLiteralWindowUpper,
    LiteralWindowUpper, one_mul] using principal_literal_windows

set_option maxHeartbeats 0 in
run_cmd
  audit ``Zeta23.RHReference.originalGz_eq_literalG .source
    [``Formalism.Gz, ``Zeta23.OPICARound6.PrimeDeficit.literalG] []
  audit ``principal_literal_windows .source
    [``Zeta23WindowArithmetic.principal_original_windows,
     ``Zeta23.RHReference.originalGz_eq_literalG, ``Zeta23.RHReference.DirectArithmeticWindowSupply]
    [``Zeta23WindowArithmetic.principal_original_windows, ``Zeta23.RHReference.originalGz_eq_literalG]
    (some ``Zeta23.RHReference.DirectArithmeticWindowSupply)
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
  audit ``Zeta23.RHReference.riemannHypothesis_direct_displacement .terminal
    [``Zeta23WindowArithmetic.principal_original_windows,
     ``Zeta23WindowArithmetic.arithmeticInputs,
     ``Zeta23WindowArithmetic.principal_level_kept,
     ``Zeta23WindowArithmetic.principal_level_gm_eq_Gz,
     ``Zeta23WindowArithmetic.principal_original_windows_of_inputs,
     ``UpperTheory.Comparison₂.level_gm_le_on_family_scales,
     ``UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter,
     ``UpperTheory.Zero.LLC.recTExists,
     ``Zeta23.RHReference.originalGz_eq_literalG,
     ``Zeta23.RHReference.principal_literal_windows,
     ``Zeta23.RHReference.displacement_le_of_cofinal_energy_upper,
     ``Zeta23.RHReference.displacement_le_of_cofinal_literal_windows,
     ``Zeta23.RHReference.displacement_eq_zero_of_direct_windows,
     ``Zeta23.RHReference.riemannHypothesis_of_direct_windows_via_displacement,
     ``Zeta23.RHReference.literal_energy_le_of_window,
     ``Zeta23.RHReference.cofinal_energy_upper_of_windows,
     ``Zeta23.OPICATerminal.eventual_literalGEnergy_ge_rpow,
     ``Zeta23.OPICATerminal.eventual_energy_growth_of_right_zero,
     ``Deduction.landau_window,
     ``Deduction.poleData,
     ``Zeta23.OPICATerminal.displacement_bound,
     ``Zeta23.ExceptionalZero.isNontrivialZero_of_mathlib_nontrivialZero]
    [``Zeta23.RHReference.riemannHypothesis_of_direct_windows_via_displacement,
     ``Zeta23.RHReference.principal_literal_windows]
    (some ``RiemannHypothesis)
    (forbidden := forbidden)
