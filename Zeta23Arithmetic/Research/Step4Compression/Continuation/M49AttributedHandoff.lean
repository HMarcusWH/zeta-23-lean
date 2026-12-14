import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedHandoff
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49ExactLong
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25AggregateComposition
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.Targets
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48AttributedShort
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M22AttributedGeneratorRefactor

/-! ATTRIBUTED RECONSTRUCTION only. The M22 period-generator and M24 short
normalization bodies adapt Alpöge / Claude / Anthropic, upstream
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
Quarantine for any cut forbidding these mechanisms. All uncompiled. -/

noncomputable section
open Real Parameters Module
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34Plus
variable {P : Parameters}

theorem m49_attributed_tagged_candidate (D : Data P) : Nonempty (M49TaggedReceipt D) :=
  m49_tagged_receipt D (m48_attributed_strong_prefix_candidate D) (m22_period_generators_attributed_refactor D)

theorem m49_attributed_paid_candidate (P : Parameters) (D : Data P) : PaidStrongCompletion D := by
  obtain ⟨r⟩ := m49_attributed_tagged_candidate D
  exact m49_paid_of_tagged D r

theorem m49_attributed_selected_lower_candidate : long_forms_independent_selected_quotient_target := by
  intro P D
  obtain ⟨r⟩ := m49_attributed_tagged_candidate D
  exact m49_selected_lower_of_tagged D r

theorem m49_attributed_aggregate_type_candidate : joint_aggregate_supply_target :=
  (m25_suppliers_of_common m49_attributed_paid_candidate).2.1

theorem m49_attributed_remainder_candidate (D : Data P) :
    D.m*D.remainder≤(23/2:ℝ)*(D.logB*D.budget) := by
  obtain ⟨r⟩ := m49_attributed_tagged_candidate D
  exact m49_remainder_eleven_half D r

/-- Literal old arbitrary-prefix type, still attributed and unqualified. -/
theorem m49_attributed_exact_long_type_candidate : long_forms_independent_target := by
  intro P D n
  exact m49_exact_long_direct D (m22_period_generators_attributed_refactor D) n

end Zeta23Arithmetic.Research.Step4Compression.Continuation
