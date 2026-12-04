import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorData
import Zeta23.Step4Compression.Weighted.S1.Targets
import Zeta23.Step4Compression.Weighted.S2.Targets

/-! The population statements retain the actual tagged supply and selector premises. -/

noncomputable section
open Zeta23.Step4Compression.Weighted.S1
open Zeta23.Step4Compression.Weighted.S2
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M50Population

def ParameterBalanced : Prop :=
  M50TaggedSupply → Zeta23Arithmetic.Research.Step4Compression.Continuation.ParameterBalanced

def AllowedTolerance : Prop :=
  M50TaggedSupply → M50SelectorSchedule → AllowedToleranceUpper

def SelectorFreeTargets : Prop :=
  M50TaggedSupply →
    independent_slack_or_balanced_supplier_relaxed_power_target ∧
    independent_slack_or_balanced_supplier_balanced_windows_target

def PopulationTargets : Prop :=
  AllowedToleranceUpper →
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target

def SixOfTagged : Prop :=
  M50TaggedSupply → M50SelectorSchedule →
    independent_slack_or_balanced_supplier_relaxed_power_target ∧
    independent_slack_or_balanced_supplier_balanced_windows_target ∧
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target

end Step4PR333Expected.M50Population
