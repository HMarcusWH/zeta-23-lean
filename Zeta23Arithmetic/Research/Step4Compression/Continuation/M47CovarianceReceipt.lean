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
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Coordinate covariance is first proved on an abstract finite-dimensional
lifted submodule, with the original pairing supplied explicitly. The row
equivalence, ranges and representation are not changed by this transport. -/
private theorem m47_covariance_coordinates
    {X V G : Type*} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Group G]
    (W : Submodule ℂ X) (L : Submodule ℂ V) [FiniteDimensional ℂ (↥L)]
    (lift : W ≃ₗ[ℂ] L) (F : G → Submodule ℂ W)
    (rho : G →* End ℂ L) (d : ℕ) (hd : finrank ℂ L = d)
    (pair : W → W → ℂ)
    (hpair : ∀ x y, ⟪lift x,lift y⟫_ℂ = pair x y)
    (hU : ∀ s x y, ⟪rho s x,rho s y⟫_ℂ = ⟪x,y⟫_ℂ)
    (hR : ∀ s, (F s).map lift.toLinearMap =
      ((F 1).map lift.toLinearMap).map (rho s)) :
    ∃ (e : W ≃ₗ[ℂ] (Fin d → ℂ)) (Q U : G → Matrix (Fin d) (Fin d) ℂ),
      (∀ x y : W, (∑ i, star (e x i)*e y i)=pair x y) ∧
      (∀ s, IsRangeProjection (Q s) ((F s).map e.toLinearMap)) ∧
      U 1=1 ∧ (∀ s t,U (s*t)=U s*U t) ∧
      (∀ s,(U s)ᴴ*U s=1 ∧ U s*(U s)ᴴ=1) ∧
      (∀ s,Q s=U s*Q 1*(U s)ᴴ) := by
  let b := (stdOrthonormalBasis ℂ (↥L)).reindex (finCongr hd)
  let e := lift.trans (m47Coord b)
  let R (s : G) : Submodule ℂ L := (F s).map lift.toLinearMap
  let Q (s : G) := m47Matrix b (R s).starProjection.toLinearMap
  let U (s : G) := m47Matrix b (rho s)
  refine ⟨e,Q,U,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    exact (m47_coord_inner b (lift x) (lift y)).trans (hpair x y)
  · intro s
    change IsRangeProjection (m47Matrix b (R s).starProjection.toLinearMap)
      ((F s).map ((m47Coord b).toLinearMap.comp lift.toLinearMap))
    rw [Submodule.map_comp]
    exact m47_matrix_projection b (R s)
  · change m47Matrix b (rho 1) = 1
    rw [map_one,m47_matrix_one] <;>
      (ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  · intro s t
    change m47Matrix b (rho (s*t))=m47Matrix b (rho s)*m47Matrix b (rho t)
    rw [map_mul]
    exact m47_matrix_mul b _ _
  · intro s
    obtain ⟨hl,hr⟩ := m47_matrix_unitary b rho hU s
    constructor
    · change (m47Matrix b (rho s))ᴴ * m47Matrix b (rho s) = _
      rw [hl] <;>
        (ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
    · change m47Matrix b (rho s) * (m47Matrix b (rho s))ᴴ = _
      rw [hr] <;>
        (ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  · intro s
    have hRs : R s = (R 1).map (rho s) := hR s
    have htransport (x : L) :
        (R s).starProjection (rho s x)=rho s ((R 1).starProjection x) := by
      apply (R s).eq_starProjection_of_mem_of_inner_eq_zero
      · rw [hRs]
        exact ⟨(R 1).starProjection x,(R 1).starProjection_apply_mem x,rfl⟩
      · intro w hw
        rw [hRs] at hw
        obtain ⟨z,hz,rfl⟩ := hw
        rw [←map_sub,hU s]
        exact (R 1).starProjection_inner_eq_zero x z hz
    change m47Matrix b (R s).starProjection.toLinearMap =
      m47Matrix b (rho s)*m47Matrix b (R 1).starProjection.toLinearMap*(m47Matrix b (rho s))ᴴ
    rw [m47_matrix_adjoint,m47_rep_adjoint rho hU,←m47_matrix_mul,←m47_matrix_mul]
    apply congrArg (m47Matrix b)
    apply LinearMap.ext
    intro x
    change (R s).starProjection x = rho s ((R 1).starProjection (rho s⁻¹ x))
    have hx := htransport (rho s⁻¹ x)
    rw [m47_rep_inverse rho s x] at hx
    exact hx

end Zeta23Arithmetic.Research.Step4Compression.Continuation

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
  letI : FiniteDimensional ℂ (↥D.m47LiftedRows) := D.m47LiftEquiv.finiteDimensional
  exact m47_covariance_coordinates D.rows D.m47LiftedRows D.m47LiftEquiv
    (fun s : D.G => (D.projectedPoincare s).range) D.m47PhysicalRep D.rowDim
    D.m47_lifted_dim (fun x y => ⟪D.Θ 1 x,D.Θ 1 y⟫_ℂ)
    (fun x y => rfl) D.m47_physical_unitary D.m47_physical_range_covariance
end Data
