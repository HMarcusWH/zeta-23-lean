import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48HybridNormalization
import Zeta23Arithmetic.Research.Step4Compression.S4.CompletionReceipt
import Zeta23Arithmetic.Research.Step4Compression.S4.WholeSourceIndex

/-! Research candidate, not qualified. The exact R3-04 whole-source index
retains the individual marked-operator arithmetic and physical transfer.
Only its final scalar budget is weakened to fill the original interface. -/

noncomputable section
open Finset Module Parameters Real Submodule LevelPlaces.LevelForm
open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
variable {P : Parameters}

/-- Choose the same rational scale and ordinary generating set before
all caller families. Retain the sharper index separately from the original
normalization field, on the very same scale. -/
theorem m48_whole_source_normalization (D : Data P) :
    ∃ w : M48Normalization D,
      (∀ l [Fact l.Prime], ‖(w.q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l) ∧
      ∀ (t : Finset D.G) (n : ℕ) (y : Fin n → D.rows),
        (∀ i, y i ∈ Set.image2 (fun s φ => m48ScaledMap D w.q s φ)
          (t : Set D.G) D.integralRamified) →
        D.IndexLe y ((128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2)) *
          t.card * finrank ℂ D.Column * D.budget) := by
  obtain ⟨q, hq, hlog, hv⟩ := D.exists_hybrid_rational_scale
  obtain ⟨S, hS, hspan, hnorm⟩ := D.hybrid_short_norm q hq hlog
  have hB : 0 ≤ D.budget := (Data.HasLogBound.pos D).le
  let w : M48Normalization D := {
    q := q
    q_pos := hq
    S := S
    integral := hS
    spanning := hspan
    norm_bound := fun φ hφ s σ => (hnorm φ hφ s σ).trans (exp_le_exp.mpr
      (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg P.d))))
    index_bound := by
      intro t n y hy
      obtain ⟨e, he, hmatrix⟩ := D.m48_whole_source_family_index hv t y hy
      refine ⟨e, ?_, hmatrix⟩
      intro U
      have hfactor : 0 ≤ (t.card : ℝ) * finrank ℂ D.Column * D.budget := by positivity
      have h := mul_le_mul_of_nonneg_right D.m48_cost_ratio_affordable hfactor
      exact (he U).trans (by simpa only [one_mul, mul_assoc] using h) }
  exact ⟨w, hv, fun t _ y hy => D.m48_whole_source_family_index hv t y hy⟩

/-- The original S4.06 target uses the original index bound. The sharper
certificate above proves this bound for all caller families before the
strong prefix and its actual common period are selected. -/
theorem full_s4_defect_supplier_of_whole_source : FullDefectSupplier := by
  have tags : M50TaggedSupply := taggedSupply_iff_normalization_via_trace.mpr (by
    intro P D
    obtain ⟨w, _, _⟩ := m48_whole_source_normalization D
    exact ⟨w⟩)
  intro P D
  obtain ⟨r⟩ := tags P D
  obtain ⟨hheight, hbudget⟩ := S4.height_completion_receipt D r
  exact ⟨r.prefix.w.basis.n, r.completion.k, r.prefix.w.basis.y,
    m49PrefixV D r.prefix, m49PrefixDelta D r.prefix, D.b ^ 3 / 4, 0, hheight, hbudget⟩

/-- The original S4.05 height witness is the same construction. -/
theorem full_s4_defect_height_of_whole_source : FullDefectHeightSupply := by
  intro P D
  obtain ⟨n, k, y, V, δ, K, J, hheight, _⟩ := full_s4_defect_supplier_of_whole_source P D
  exact ⟨n, k, y, V, δ, K, J, hheight⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
