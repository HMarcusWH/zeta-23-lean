import Zeta23Arithmetic.Research.Step4Compression.Continuation.DirectHalfCoverage
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26RebaseDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49QuotientReceipt
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M28JointCompletion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData
import Zeta23Arithmetic.Research.Step4Compression.S3.LongFormsOfRowPos
import Zeta23Arithmetic.Research.Step4Compression.S4.Targets
import Zeta23Arithmetic.Research.Step4Compression.S4Q.Targets
import Zeta23Arithmetic.Research.Step4Compression.S34.Targets
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.Targets

/-! Use the prefix's own positive row dimension for the backward comparison.
The quotient, its paired height, the charged index and the joint budgets
all come from the tagged receipt supplied at the given datum. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
open Zeta23Arithmetic.Research.Step4Compression
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Parameters}

/-- The backward height uses the dimension field of the chosen prefix. -/
theorem quotient_of_tagged_row_pos (D : Data P) (r : M49TaggedReceipt D) :
    FullQuotientCompletion D r.prefix.w.basis.n r.completion.k r.prefix.w.basis.y
      (m49PrefixV D r.prefix) (m49PrefixDelta D r.prefix) (m49Q D r.completion.k) (m49G D) := by
  let w := r.completion
  exact ⟨w.z,w.θ,m49Gamma D w.period w.θ,w.e,m49Lattice D w.θ,
    m49_theta_injective w,w.independent,w.dim_eq,w.fit,(m49_vol_nonzero w).1,
    (m49_vol_nonzero w).2,Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit r.prefix.d_pos,
    w.prefix_cov,m49_schur_price w,m49_gamma_nonzero w,m49_gamma_height_donor w,w.sum_e,
    m49_pairing_integral w,m49_recombine w⟩

/-- Strong completion with the family, complement and index of the given tag. -/
theorem paid_of_tagged_row_pos (D : Data P) (r : M49TaggedReceipt D) : PaidStrongCompletion D := by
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
    p.strong_rank,rfl,p.w.index,rfl,quotient_of_tagged_row_pos D r,m49_price_quarter w,h12,h12.trans hB⟩
  intro j
  rw [← p.w.used_span]
  exact subset_span ⟨j,rfl⟩

/-- The fixed-prime rebasing argument needs only the coefficient twelve. -/
theorem twelve_remainder_of_tagged_row_pos (supply : M50TaggedSupply) : TwelveRemainderSupply :=
  fun P D => (supply P D).elim (fun r => m25_star_twelve_of_common P D (paid_of_tagged_row_pos D r))

/-- Eight original selected-family interfaces discharge from a universal tagged
receipt. The arbitrary-prefix long-form interface has different quantifiers. -/
theorem shared_targets_of_tagged_supply (supply : M50TaggedSupply) :
    S4.heightLe_volume_rows_defect_priced_target ∧ S4.defect_budget_admissible_scales_target ∧
    S4Q.data_integral_quotient_completion_target ∧ S4Q.quotient_budget_admissible_scales_target ∧
    S34.data_joint_coverage_quotient_supplier_target ∧ S34.data_joint_coverage_defect_supplier_target ∧
    S34Plus.long_forms_independent_selected_quotient_target ∧ S34Plus.joint_aggregate_supply_target := by
  have paid (P : Parameters) (D : Data P) : PaidStrongCompletion D :=
    (supply P D).elim (paid_of_tagged_row_pos D)
  obtain ⟨hquot,hagg,hdef⟩ := m25_suppliers_of_common paid
  obtain ⟨hjointQ,hjointD⟩ := m28_joint_suppliers_of_half_paid (fun _ D => directStrongHalfCoverage D) paid
  refine ⟨?_, hdef, ?_, hquot, hjointQ, hjointD, ?_, hagg⟩
  · intro P D
    obtain ⟨n,k,y,V,δ,K,J,hw,_⟩ := hdef P D
    exact ⟨n,k,y,V,δ,K,J,hw⟩
  · intro P D
    obtain ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,hV,hfull,_⟩ := hquot P D
    exact ⟨n,k,y,V,δ,Q,g,hn,hk,hi,hI,hV,hfull⟩
  · intro P D
    obtain ⟨r⟩ := supply P D
    let p := r.prefix
    let w := r.completion
    have hq := quotient_of_tagged_row_pos D r
    exact ⟨p.w.basis.n,w.k,p.w.basis.y,m49PrefixV D p,m49PrefixDelta D p,
      m49Q D w.k,m49G D,p.n_pos,w.dim_eq.symm,p.w.basis.row_independent,p.w.index,
      hq,m25_lower_of_common_quotient P D _ _ _ _ _ _ _ hq⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
