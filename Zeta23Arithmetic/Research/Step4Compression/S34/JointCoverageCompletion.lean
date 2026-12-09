import Zeta23Arithmetic.Research.Step4Compression.Continuation.SharedCompletionSuppliers

/-! Project both joint receipts from one specified family. The used translates,
rows, complementary dimension, local index, height and both numerical prices
are fixed by the input tag, including after a rebase. -/
noncomputable section
open Real Module Submodule
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Zeta23Arithmetic.Research.Step4Compression.S34

/-- The projections below use the same `tag.prefix.w.basis.y` and completion.
The coverage threshold and the two final budgets refer to its used translates. -/
structure TaggedJointCompletion {P : Parameters} (D : Data P) (tag : M49TaggedReceipt D) : Prop where
  quotient : FullQuotientCompletion D tag.prefix.w.basis.n tag.completion.k tag.prefix.w.basis.y
    (m49PrefixV D tag.prefix) (m49PrefixDelta D tag.prefix) (m49Q D tag.completion.k) (m49G D)
  defect : FullDefectCompletion D tag.prefix.w.basis.n tag.completion.k tag.prefix.w.basis.y
    (m49PrefixV D tag.prefix) (m49PrefixDelta D tag.prefix) (D.b^3/4) 0
  price : m49Q D tag.completion.k + tag.completion.k * m49G D ≤ tag.completion.k * (D.b^3/4)
  sharpBudget : (2*(D.rowDim:ℝ) + tag.prefix.w.basis.n)*(D.logB*D.budget) +
    2*m49PrefixDelta D tag.prefix + m49Q D tag.completion.k + tag.completion.k*m49G D -
    tag.completion.k*D.mainHeight ≤ (23/2 : ℝ)*tag.prefix.w.basis.n*(D.logB*D.budget)
  coverage : SourceCoverage D ((finrank ℂ D.Column:ℝ)/(2*D.rowDim))
    (103*(D.rowDim:ℝ)/D.b^4) (1/D.b^4)
  translateCount : tag.prefix.w.basis.used.card ≤
    Nat.ceil (log (1/(1/D.b^4))/((finrank ℂ D.Column:ℝ)/(2*D.rowDim)))
  rank : (D.rowDim:ℝ) - 103*(D.rowDim:ℝ)/D.b^4 - (1/D.b^4)*D.rowDim ≤ tag.prefix.w.basis.n
  quotientBudget : tag.completion.k*(D.logB^2*D.budget-D.mainHeight-D.logB*D.budget) +
    m49Q D tag.completion.k + tag.completion.k*m49G D + 2*m49PrefixDelta D tag.prefix ≤
    D.rowDim*(D.logB^2*D.budget-3*(D.logB*D.budget))
  defectBudget : (103*(D.rowDim:ℝ)/D.b^4+(1/D.b^4)*D.rowDim) *
    max (D.logB^2*D.budget+D.b^3/4-D.mainHeight-D.logB*D.budget) 0 +
    2*(tag.prefix.w.basis.used.card:ℝ)*finrank ℂ D.Column*D.budget + 0 ≤
    D.rowDim*(D.logB^2*D.budget-3*(D.logB*D.budget))

theorem joint_short_completion_receipt {P : Parameters} (D : Data P) (tag : M49TaggedReceipt D) :
    TaggedJointCompletion D tag := by
  let p := tag.prefix
  let w := tag.completion
  let L := D.logB*D.budget
  have hfull := quotient_of_tagged_row_pos D tag
  have hp := m49_price_quarter w
  have hsharp : (2*(D.rowDim:ℝ)+p.w.basis.n)*L+2*m49PrefixDelta D p +
      m49Q D w.k+w.k*m49G D-w.k*D.mainHeight ≤ (23/2:ℝ)*p.w.basis.n*L := by
    dsimp only [p,w,L] at hp ⊢
    nlinarith only [hp,m49_tagged_budget D tag]
  obtain ⟨hcov,hc2⟩ := m28_joint_coverage_of_half P D (directStrongHalfCoverage D)
  have hb : 1000 ≤ D.b := D.le_of_hasLogBound
  have hell : 64 ≤ D.logB := D.le_of_hasLogBound
  have hd : 0 < (D.rowDim:ℝ) := by exact_mod_cast p.d_pos
  have hc : 0 < (finrank ℂ D.Column:ℝ) := by exact_mod_cast p.c_pos
  have hn : 0 < (p.w.basis.n:ℝ) := by exact_mod_cast p.n_pos
  have hdim : (p.w.basis.n:ℝ)+(w.k:ℝ) = D.rowDim := by exact_mod_cast w.dim_eq.symm
  have hL : 1 ≤ L := by dsimp [L]; exact D.le_of_hasLogBound
  have hq : (p.w.basis.used.card:ℝ)*finrank ℂ D.Column ≤
      (80/19:ℝ)*D.rowDim*D.logB+finrank ℂ D.Column := by simpa [Data.b] using p.strong_cost
  obtain ⟨hcount,hrank⟩ := m28_same_family_limits D.b D.logB (finrank ℂ D.Column)
    D.rowDim p.w.basis.used.card p.w.basis.n hb hc hd hc2 hell (by simp [Data.b]) hq p.strong_rank
  have hnL : 0 ≤ (p.w.basis.n:ℝ)*L := mul_nonneg hn.le (by linarith only [hL])
  have hweak := mul_le_mul_of_nonneg_right (show (23/2:ℝ) ≤ D.logB by linarith) hnL
  have hqb := (quotient_joint_budget_rewrite p.w.basis.n D.rowDim w.k D.mainHeight L
    (m49PrefixDelta D p) (m49Q D w.k) (m49G D) (D.logB^2*D.budget) hdim hn).mp (by
      dsimp only [L] at hsharp hweak ⊢
      nlinarith only [hsharp,hweak])
  have htol := m28_joint_tolerance_budget D.b D.logB (finrank ℂ D.Column)
    D.rowDim p.w.basis.used.card L D.mainHeight D.budget hb hd hc2 hell hL
    (Data.HasLogBound.pos D).le rfl (m25_raw_main_height_abs P D) hq
  have heq : D.logB*L = D.logB^2*D.budget := by dsimp [L]; ring
  rw [heq] at htol
  refine ⟨hfull,m25_defect_of_paid_quotient P D _ _ _ _ _ _ _ hfull hp,hp,hsharp,hcov,?_,
    hrank,hqb,?_⟩
  · exact_mod_cast hcount.trans (Nat.le_ceil _)
  · simpa only [add_zero,L] using htol

/-- Erase the tag only when passing to the two legacy existential interfaces. -/
theorem TaggedJointCompletion.jointReceipts {P : Parameters} {D : Data P} {tag : M49TaggedReceipt D}
    (h : TaggedJointCompletion D tag) : JointQuotientReceipt D ∧ JointDefectReceipt D := by
  let p := tag.prefix
  let w := tag.completion
  let t := p.w.basis.used
  have hy : ∀ i, p.w.basis.y i ∈ (⨆ s ∈ p.w.basis.used, (D.projectedPoincare s).range) := by
    intro j
    rw [← p.w.used_span]
    exact subset_span ⟨j,rfl⟩
  let μ : ℝ := (finrank ℂ D.Column:ℝ)/(2*D.rowDim)
  let r : ℝ := 103*(D.rowDim:ℝ)/D.b^4
  let ε : ℝ := 1/D.b^4
  constructor
  · exact ⟨μ,r,ε,h.coverage,t,p.w.basis.n,w.k,p.w.basis.y,m49PrefixV D p,m49PrefixDelta D p,
      m49Q D w.k,m49G D,h.translateCount,p.n_pos,w.dim_eq.symm,p.w.basis.row_independent,
      p.w.used_dim,hy,h.rank,le_rfl,p.w.index,le_rfl,h.quotient,h.quotientBudget⟩
  · exact ⟨μ,r,ε,h.coverage,t,p.w.basis.n,w.k,p.w.basis.y,m49PrefixV D p,m49PrefixDelta D p,
      D.b^3/4,0,h.translateCount,⟨p.n_pos,w.dim_eq.symm,p.w.basis.row_independent,p.w.index,
        le_rfl,h.defect⟩,p.w.used_dim,hy,h.rank,le_rfl,h.defectBudget⟩

end Zeta23Arithmetic.Research.Step4Compression.S34
