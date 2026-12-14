import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35OrbitAverageCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43Coordinates

/-! Coordinate transport for the orbit average and invariant-copy projections. -/

noncomputable section
open Module Matrix Finset Submodule LinearMap OrthonormalBasis
open scoped InnerProductSpace Matrix BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
variable {G W : Type*} [Group G] [Fintype G] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {n : ℕ}
variable (b : OrthonormalBasis (Fin n) ℂ W)

/-- The uniform matrix average is exactly the matrix of the physical mean. -/
theorem m43_matrix_mean (rho : G →* End ℂ W) (R : Submodule ℂ W) :
    averageProjection (fun g=>m43Matrix b (m35OrbitProj rho R g))=
      m43Matrix b (m35OrbitMean rho R) := by
  simp [averageProjection, m35OrbitMean, m43Matrix, map_sum, map_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]

/-- Matrix covariance follows from the literal unitary orbit, not from
postulated covariance on abstract blocks. -/
theorem m43_matrix_covariance (rho : G →* End ℂ W)
    (hU : ∀ g x y,⟪rho g x,rho g y⟫_ℂ=⟪x,y⟫_ℂ) (R : Submodule ℂ W) (g : G) :
    m43Matrix b (m35OrbitProj rho R g)=m43Matrix b (rho g)*
      m43Matrix b (m35OrbitProj rho R 1)*(m43Matrix b (rho g))ᴴ := by
  rw [m43_matrix_adjoint,m43_rep_adjoint rho hU,←m43_matrix_mul,←m43_matrix_mul]
  congr 1
  ext x
  have h := m35_orbit_proj_transport rho hU R g 1 (rho g⁻¹ x)
  simpa only [mul_one,m43_rep_inverse rho,Module.End.mul_apply] using h

/-- A genuine invariant copy projection is fixed under conjugation. -/
theorem m43_invariant_copy_matrix (rho : G →* End ℂ W)
    (hU : ∀ g x y,⟪rho g x,rho g y⟫_ℂ=⟪x,y⟫_ℂ)
    (R : Submodule ℂ W) (hR : M35Invariant rho R) (g : G) :
    (m43Matrix b (rho g))ᴴ*m43Matrix b R.starProjection.toLinearMap*m43Matrix b (rho g)=
      m43Matrix b R.starProjection.toLinearMap := by
  have hmap : R.map (rho g)=R := by
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩; exact hR g y hy
    · intro x hx
      exact ⟨rho g⁻¹ x,hR g⁻¹ x hx,m43_rep_inverse rho g x⟩
  have hcomm : R.starProjection.toLinearMap*rho g=rho g*R.starProjection.toLinearMap := by
    ext x
    simpa [hmap,Module.End.mul_apply] using m35_projection_unitary_transport rho hU R g x
  rw [Matrix.mul_assoc,←m43_matrix_mul,hcomm,m43_matrix_mul,←Matrix.mul_assoc,
    (m43_matrix_unitary b rho hU g).1,Matrix.one_mul]
end Zeta23Arithmetic.Research.Step4Compression.Continuation
