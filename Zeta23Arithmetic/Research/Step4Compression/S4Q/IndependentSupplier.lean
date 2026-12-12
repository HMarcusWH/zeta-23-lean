import Zeta23Arithmetic.Research.Step4Compression.Continuation.HybridCompletionSuppliers
import Zeta23Arithmetic.Research.Step4Compression.S4Q.FullClosure

/-! M48 supplies the normalized prefix with the retained served-prime and
level-prime estimates. The Schur complement and index use that prefix. -/
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

theorem quotient_budget_admissible_scales : quotient_budget_admissible_scales_target :=
  shared_targets_via_m48_hybrid.2.2.2.1

theorem data_integral_quotient_completion : data_integral_quotient_completion_target := by
  intro P D
  obtain ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,hV,hfull,_⟩ := quotient_budget_admissible_scales P D
  exact ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,hV,hfull⟩

theorem star_inequality_via_quotient_completion {P : Parameters} {D : Data P} :
    D.m * D.remainder ≤ D.logB^2 * D.budget :=
  star_of_quotient_receipt D (quotient_supplier_of_full_receipts quotient_budget_admissible_scales P D)

end Zeta23Arithmetic.Research.Step4Compression.S4Q
