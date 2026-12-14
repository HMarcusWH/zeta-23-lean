import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorData
import Zeta23.Step4Compression.Weighted.S1.Targets
import Zeta23.Step4Compression.Weighted.S2.Targets

/-! Independent statements for the attributed M50 supply and conditional receivers. -/

noncomputable section
open Zeta23.Step4Compression.Weighted.S1
open Zeta23.Step4Compression.Weighted.S2
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M50AttributedHandoff

def TaggedSupply : Prop := M50TaggedSupply

def SixWithSelector : Prop :=
  M50RestrictedSelector →
    independent_slack_or_balanced_supplier_relaxed_power_target ∧
    independent_slack_or_balanced_supplier_balanced_windows_target ∧
    countRich_good_supplier_target ∧
    countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧
    selected_prime_pointwise_supplier_target

end Step4PR333Expected.M50AttributedHandoff
