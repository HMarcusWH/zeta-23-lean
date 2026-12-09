import Zeta23Arithmetic.Research.Step4Compression.Continuation.SharedCompletionSuppliers

/-! The selected prefix, its completion, and its own index and covolume
appear at their actual values. The defect uses the quarter price. -/
noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S4

theorem height_completion_receipt {P : Parameters} (D : Data P) (r : M49TaggedReceipt D) :
    DefectHeightWitness D r.prefix.w.basis.n r.completion.k r.prefix.w.basis.y
      (m49PrefixV D r.prefix) (m49PrefixDelta D r.prefix) (D.b^3/4) 0 ∧
    (2*(D.rowDim : ℝ) + r.prefix.w.basis.n)*(D.logB*D.budget) +
      2*m49PrefixDelta D r.prefix + 0 + (r.completion.k : ℝ)*(D.b^3/4-D.mainHeight) ≤
      r.prefix.w.basis.n * (D.logB^2*D.budget) := by
  have hfull := m25_defect_of_paid_quotient P D _ _ _ _ _ _ _
    (quotient_of_tagged_row_pos D r) (m49_price_quarter r.completion)
  refine ⟨⟨r.prefix.n_pos,r.completion.dim_eq.symm,r.prefix.w.basis.row_independent,
    r.prefix.w.index,le_rfl,hfull⟩,?_⟩
  have hnonneg : 0 ≤ (r.prefix.w.basis.n : ℝ) * (D.logB * D.budget) :=
    mul_nonneg (Nat.cast_nonneg _) (Data.HasLogBound.pos D).le
  have hell : 64 ≤ D.logB := D.le_of_hasLogBound
  have hweak := mul_le_mul_of_nonneg_right (show (23/2 : ℝ) ≤ D.logB by linarith) hnonneg
  nlinarith only [m49_tagged_budget D r,hweak]

end Zeta23Arithmetic.Research.Step4Compression.S4
