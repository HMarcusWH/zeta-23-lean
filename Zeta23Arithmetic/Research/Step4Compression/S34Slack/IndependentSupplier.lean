import Zeta23Arithmetic.Research.Step4Compression.Continuation.HybridCompletionSuppliers
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26Downstream

/-! The two registered S34S.08 propositions follow from the same rational
normalization on every arithmetic datum, including every admissible rebase.
The served-prime and level-prime bounds of M48 retain their attribution. -/
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The selected prefix supplies a positive row dimension on each rebased datum.
Its coefficient-twelve bound holds before the second scale is selected. -/
theorem parameter_balanced_via_m48_hybrid : ParameterBalanced :=
  m26_parameter_balanced_of_twelve
    (twelve_remainder_of_tagged_row_pos m50_tagged_supply_of_m48_hybrid)

/-- S34S.08 relaxed-power. The last component of the common completion supplies
its full aggregate at every rebase, giving the exponent σ = 0. -/
theorem independent_slack_or_balanced_supplier :
    independent_slack_or_balanced_supplier_relaxed_power_target :=
  m26_relaxed_power_of_full shared_targets_via_m48_hybrid.2.2.2.2.2.2.2

/-- S34S.08 balanced-windows. The first-scale amplitude at a fixed prime is
uniform throughout each complete window. -/
theorem independent_slack_or_balanced_supplier_balanced_windows :
    independent_slack_or_balanced_supplier_balanced_windows_target :=
  m26_balanced_supplier_of_parameter_balanced parameter_balanced_via_m48_hybrid

end Zeta23Arithmetic.Research.Step4Compression.S34Slack
