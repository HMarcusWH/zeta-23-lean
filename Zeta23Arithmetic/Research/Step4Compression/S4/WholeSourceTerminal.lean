import Zeta23Arithmetic.Research.Step4Compression.Continuation.WholeSourceDiscountedCompletion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M51M50Handoff
import Zeta23Arithmetic.Research.Step4Compression.S4.FullClosure

/-!
Candidate terminal composition using the actual discounted S4 witness.
The retained specialist arithmetic, period, reciprocal height, and polar
moment inputs keep the attribution of their source declarations.
-/
noncomputable section
open Filter Module Parameters Real Zeta23Arithmetic.Principal
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23.Step4Compression.Weighted

namespace Zeta23Arithmetic.Research.Step4Compression.S4

/-- Use the completion's own rows, index, period and budget. -/
theorem defect_budget_admissible_scales_of_discounted_source :
    defect_budget_admissible_scales_target := by
  intro P D
  obtain ⟨_, _, _, _, _, _, A, w, _, hheight, hbudget⟩ :=
    whole_source_discounted_completion D
  exact ⟨A.n, w.k, A.y, _, _, D.b ^ 3 / 4, 0,
    hheight, by simpa only [add_zero] using hbudget⟩

theorem heightLe_volume_rows_defect_priced_of_discounted_source :
    heightLe_volume_rows_defect_priced_target := by
  intro P D
  obtain ⟨n, k, y, V, δ, K, J, hheight, _⟩ :=
    defect_budget_admissible_scales_of_discounted_source P D
  exact ⟨n, k, y, V, δ, K, J, hheight⟩

theorem star_inequality_via_discounted_whole_source {P : Parameters} {D : Data P} :
    D.m * D.remainder ≤ D.logB ^ 2 * D.budget :=
  star_of_defect_receipt D
    (defect_supplier_of_full_receipts defect_budget_admissible_scales_of_discounted_source P D)

theorem eventually_primeError_le_rpow_via_discounted_whole_source (P : Parameters) {ε : ℝ}
    (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + (2 : ℝ)⁻¹ - 1) :=
  parameter_upper_of_star m51_signed_selector_candidate
    (fun _ D => star_inequality_via_discounted_whole_source (D := D)) P ε h.1 h.2

theorem principal_weighted_upper_via_discounted_whole_source :
    ∀ β : ℝ, 1 / 2 < β → β < 1 → PrincipalWeightedUpper β :=
  principal_upper_family_of_parameter_upper fun P ε h0 h1 =>
    eventually_primeError_le_rpow_via_discounted_whole_source P (ε := ε) ⟨h0, h1⟩

theorem riemannHypothesis_s4_discounted_whole_source : RiemannHypothesis :=
  rh_of_principal_upper_family principal_weighted_upper_via_discounted_whole_source

end Zeta23Arithmetic.Research.Step4Compression.S4
