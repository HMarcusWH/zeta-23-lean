import Zeta23Arithmetic.Research.Step4Compression.S34.JointCoverageCompletion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff

/-! On both paths the hybrid M48 normalization provides the tag and retains
the served-prime and level-prime inputs. The prime upper uses M51's signed window. -/
open Zeta23Arithmetic.Principal
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23.Step4Compression.Weighted
namespace Zeta23Arithmetic.Research.Step4Compression.S34

theorem data_joint_coverage_quotient_supplier : data_joint_coverage_quotient_supplier_target := by
  intro P D
  obtain ⟨r⟩ := m50_tagged_supply_of_m48_hybrid P D
  exact (joint_short_completion_receipt D r).jointReceipts.1

theorem data_joint_coverage_defect_supplier : data_joint_coverage_defect_supplier_target := by
  intro P D
  obtain ⟨r⟩ := m50_tagged_supply_of_m48_hybrid P D
  exact (joint_short_completion_receipt D r).jointReceipts.2

theorem principal_weighted_upper_via_joint_compression :
    ∀ β : ℝ, 1/2 < β → β < 1 → PrincipalWeightedUpper β :=
  principal_upper_family_of_parameter_upper <| parameter_upper_of_star m51_signed_selector_candidate
    fun P D => star_of_joint_coverage_quotient_budget P D (data_joint_coverage_quotient_supplier P D)

theorem joint_defect_upper_replay :
    ∀ β : ℝ, 1/2 < β → β < 1 → PrincipalWeightedUpper β :=
  principal_upper_family_of_parameter_upper <| parameter_upper_of_star m51_signed_selector_candidate
    fun P D => star_of_joint_coverage_defect_budget P D (data_joint_coverage_defect_supplier P D)

end Zeta23Arithmetic.Research.Step4Compression.S34
