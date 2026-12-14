import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26Downstream
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25AttributedComposition

/-!
ATTRIBUTED RECONSTRUCTION BASELINE ONLY: depends on M25, M24 and M22's
attributed period/short normalization reconstruction. All candidates are
uncompiled. Preserve Alpöge / Claude / Anthropic, original upstream
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
Do not treat this composition as an independent supplier or terminal.
-/

noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23.Step4Compression.Weighted.S1
open Zeta23.Step4Compression.Weighted.S2
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- One candidate upstream composition, six exact supplier target types.
The selector remains explicit so neither selector variant is silently
substituted for the other. The proof terms and strict-cut eligibility
of the attributed arithmetic dependencies remain unverified. -/
theorem m26_attributed_downstream_candidate (selector : SignedSelector) :
    independent_slack_or_balanced_supplier_relaxed_power_target ∧
    independent_slack_or_balanced_supplier_balanced_windows_target ∧
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target := by
  exact ⟨m26_relaxed_power_of_full m25_attributed_suppliers_candidate.2.1,
    m26_downstream_of_twelve selector m25_attributed_star_twelve_candidate⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
