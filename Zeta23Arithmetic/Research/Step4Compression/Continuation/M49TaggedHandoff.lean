import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49QuotientReceipt
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25CompletionDefinitions

/-! Projection to existing quotient and paid interfaces. Uncompiled. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters}

/-- Project to the unchanged M25 PaidStrongCompletion type. All witnesses
come from the literal tagged receipt r, including its selected set. -/
theorem m49_paid_of_tagged (D : Data P) (r : M49TaggedReceipt D) : PaidStrongCompletion D := by
  let p := r.prefix
  let w := r.completion
  have hq : (p.w.basis.used.card:ℝ)*finrank ℂ D.Column≤
      (80/19:ℝ)*D.rowDim*D.logB+finrank ℂ D.Column := by
    simpa [Data.b] using p.strong_cost
  have hnL : 0≤(p.w.basis.n:ℝ)*(D.logB*D.budget) := by
    have hL : 0 < D.logB*D.budget := Data.HasLogBound.pos D
    positivity
  have hell : 64≤D.logB := D.le_of_hasLogBound
  have h12 := (m49_tagged_budget D r).trans
    (show (23/2:ℝ)*(p.w.basis.n:ℝ)*(D.logB*D.budget)≤12*(p.w.basis.n:ℝ)*(D.logB*D.budget) by
      nlinarith only [hnL])
  have hB : 12*(p.w.basis.n:ℝ)*(D.logB*D.budget)≤p.w.basis.n*(D.logB^2*D.budget) := by
    have h := mul_le_mul_of_nonneg_right (show (12:ℝ)≤D.logB by linarith) hnL
    nlinarith only [h]
  refine ⟨p.w.basis.used,p.w.basis.n,w.k,p.w.basis.y,m49PrefixV D p,m49PrefixDelta D p,
    m49Q D w.k,m49G D,p.n_pos,w.dim_eq.symm,p.w.basis.row_independent,p.w.used_dim,?_,hq,
    p.strong_rank,rfl,p.w.index,rfl,m49_quotient_receipt w,m49_price_quarter w,h12,h12.trans hB⟩
  intro j
  rw [← p.w.used_span]
  exact subset_span ⟨j,rfl⟩

/-- Selected-quotient target without forgetting and reselecting a prefix.
This is the literal body of the existing S34P.05 selected target. -/
theorem m49_selected_lower_of_tagged (D : Data P) (r : M49TaggedReceipt D) :
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
      0<n ∧ n+k=D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
      FullQuotientCompletion D n k y V δ Q g ∧
      D.rowDim*(D.mainHeight-2*(D.logB*D.budget))≤V+2*δ+Q+k*g :=
  ⟨r.prefix.w.basis.n,r.completion.k,r.prefix.w.basis.y,m49PrefixV D r.prefix,
    m49PrefixDelta D r.prefix,m49Q D r.completion.k,m49G D,r.prefix.n_pos,
    r.completion.dim_eq.symm,r.prefix.w.basis.row_independent,r.prefix.w.index,
    m49_quotient_receipt r.completion,m49_paired_lower r.completion⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
