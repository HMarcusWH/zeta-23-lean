import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47HilbertCoordinates

/-! M47 source-specific covariance receipt. The registry names an S3.08
expected target definition that is absent from the pinned S3/Targets.lean.
The following is a new PROPOSED separate receipt, not that frozen target.
It contains exactly the physical metric, actual projection and genuine
representation/covariance clauses of the existing isotypic certificate.
No spectral or irreducibility condition is inferred from this receipt.
Uncompiled. -/
noncomputable section
open Module Finset Submodule LinearMap Matrix
open scoped InnerProductSpace Matrix BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
namespace Data
variable {P} (D : Data P)

def M47CovarianceReceipt : Prop :=
  ∃ (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
    (Q U : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ),
    (∀ x y : D.rows, (∑ i, star (e x i)*e y i)=⟪D.Θ 1 x,D.Θ 1 y⟫_ℂ) ∧
    (∀ s, IsRangeProjection (Q s)
      ((D.projectedPoincare s).range.map e.toLinearMap)) ∧
    U 1=1 ∧ (∀ s t,U (s*t)=U s*U t) ∧
    (∀ s,(U s)ᴴ*U s=1 ∧ U s*(U s)ᴴ=1) ∧
    (∀ s,Q s=U s*Q 1*(U s)ᴴ)

/-- Actual covariance directly from the source action, without the
M32--M35 metric-distortion estimates. -/
lemma m47_actual_covariance_candidate : D.M47CovarianceReceipt := by
  classical
  let b := (stdOrthonormalBasis ℂ D.m47LiftedRows).reindex
    (finCongr D.m47_lifted_dim)
  let e := D.m47LiftEquiv.trans (m47Coord b)
  let R (s : D.G) := ((D.projectedPoincare s).range).map D.m47LiftMap
  let rho := D.m47PhysicalRep
  let Q (s : D.G) := m47Matrix b (R s).starProjection.toLinearMap
  let U (s : D.G) := m47Matrix b (rho s)
  refine ⟨e,Q,U,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    exact m47_coord_inner b (D.m47LiftMap x) (D.m47LiftMap y)
  · intro s
    change IsRangeProjection (m47Matrix b (R s).starProjection.toLinearMap)
      ((D.projectedPoincare s).range.map ((m47Coord b).toLinearMap.comp D.m47LiftMap))
    rw [Submodule.map_comp]
    exact m47_matrix_projection b (R s)
  · simp [U,rho,m47_matrix_one]
  · intro s t
    change m47Matrix b (rho (s*t))=m47Matrix b (rho s)*m47Matrix b (rho t)
    rw [map_mul]
    exact m47_matrix_mul b _ _
  · exact m47_matrix_unitary b rho D.m47_physical_unitary
  · intro s
    have htransport (x : D.m47LiftedRows) :
        (R s).starProjection (rho s x)=rho s ((R 1).starProjection x) := by
      have hR : R s = (R 1).map (rho s) := D.m47_physical_range_covariance s
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · rw [hR]
        exact ⟨(R 1).starProjection x,(R 1).starProjection_apply_mem x,rfl⟩
      · intro w hw
        rw [hR] at hw
        obtain ⟨z,hz,rfl⟩ := hw
        rw [←map_sub,D.m47_physical_unitary]
        exact (R 1).starProjection_inner_eq_zero x z hz
    change m47Matrix b (R s).starProjection.toLinearMap =
      m47Matrix b (rho s)*m47Matrix b (R 1).starProjection.toLinearMap*(m47Matrix b (rho s))ᴴ
    rw [m47_matrix_adjoint,m47_rep_adjoint rho D.m47_physical_unitary,
      ←m47_matrix_mul,←m47_matrix_mul]
    congr 1
    apply LinearMap.ext
    intro x
    change (R s).starProjection x = rho s ((R 1).starProjection (rho s⁻¹ x))
    have hx := htransport (rho s⁻¹ x)
    rw [m47_rep_inverse rho s x] at hx
    exact hx
end Data
