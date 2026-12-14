import Zeta23Arithmetic.Research.Step4Compression.S4.CompletionReceipt
import Zeta23Arithmetic.Research.Step4Compression.S4.FullClosure
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff

/-! The hybrid normalization retains its served-prime and level-prime inputs.
The reciprocal height of the chosen family uses the positive row dimension
of that same prefix. -/
open Filter Parameters Zeta23Arithmetic.Principal
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23.Step4Compression.Weighted
namespace Zeta23Arithmetic.Research.Step4Compression.S4

theorem defect_budget_admissible_scales : defect_budget_admissible_scales_target := by
  intro P D
  obtain ⟨r⟩ := m50_tagged_supply_of_m48_hybrid P D
  exact ⟨r.prefix.w.basis.n,r.completion.k,r.prefix.w.basis.y,m49PrefixV D r.prefix,
    m49PrefixDelta D r.prefix,D.b^3/4,0,height_completion_receipt D r⟩

theorem heightLe_volume_rows_defect_priced : heightLe_volume_rows_defect_priced_target := by
  intro P D
  obtain ⟨n,k,y,V,δ,K,J,hw,_⟩ := defect_budget_admissible_scales P D
  exact ⟨n,k,y,V,δ,K,J,hw⟩

theorem star_inequality_via_defect_price {P : Parameters} {D : Data P} :
    D.m * D.remainder ≤ D.logB^2 * D.budget :=
  star_of_defect_receipt D (defect_supplier_of_full_receipts defect_budget_admissible_scales P D)

theorem eventually_primeError_le_rpow_via_defect_price (P : Parameters) {ε : ℝ}
    (h : 0 < ε/6 ∧ ε < 1/100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x^(8*ε + (2 : ℝ)⁻¹ - 1) :=
  parameter_upper_of_star m51_signed_selector_candidate
    (fun P D => star_inequality_via_defect_price (D := D)) P ε h.1 h.2

theorem principal_weighted_upper_via_defect_price :
    ∀ β : ℝ, 1/2 < β → β < 1 → PrincipalWeightedUpper β :=
  principal_upper_family_of_parameter_upper fun P ε h₀ h₁ =>
    eventually_primeError_le_rpow_via_defect_price P ⟨h₀,h₁⟩

end Zeta23Arithmetic.Research.Step4Compression.S4
