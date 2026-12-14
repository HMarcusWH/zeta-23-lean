import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedCore
import Zeta23Arithmetic.Research.Step4Compression.S3.LongFormsOfRowPos

/-! The selected prefix, its completion, and its own index and covolume
appear at their actual values. The defect uses the quarter price and the
same completion's direct full-Gram bound. The backward height retains the
row-positive comparison theorem and the existing arithmetic sources. -/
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
  let w := r.completion
  have hfull : FullDefectCompletion D r.prefix.w.basis.n w.k r.prefix.w.basis.y
      (m49PrefixV D r.prefix) (m49PrefixDelta D r.prefix) (D.b^3/4) 0 :=
    ⟨w.z,w.θ,m49Gamma D w.period w.θ,w.e,m49Q D w.k,m49G D,m49Lattice D w.θ,
      m49_theta_injective w,w.independent,w.dim_eq,w.fit,(m49_vol_nonzero w).1,
      (m49_vol_nonzero w).2,
      Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit r.prefix.d_pos,
      w.prefix_cov,m49_full_covolume w,by simpa using m49_price_quarter w,
      m49_gamma_nonzero w,m49_gamma_height_donor w,w.sum_e,
      m49_pairing_integral w,m49_recombine w⟩
  refine ⟨⟨r.prefix.n_pos,r.completion.dim_eq.symm,r.prefix.w.basis.row_independent,
    r.prefix.w.index,le_rfl,hfull⟩,?_⟩
  have hnonneg : 0 ≤ (r.prefix.w.basis.n : ℝ) * (D.logB * D.budget) :=
    mul_nonneg (Nat.cast_nonneg _) (Data.HasLogBound.pos D).le
  have hell : 64 ≤ D.logB := D.le_of_hasLogBound
  have hweak := mul_le_mul_of_nonneg_right (show (23/2 : ℝ) ≤ D.logB by linarith) hnonneg
  nlinarith only [m49_tagged_budget D r,hweak]

end Zeta23Arithmetic.Research.Step4Compression.S4
