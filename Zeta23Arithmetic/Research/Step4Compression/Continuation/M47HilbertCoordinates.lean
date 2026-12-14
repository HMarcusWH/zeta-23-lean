import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

/-! M47 isolates the orthonormal-coordinate operations from the archived
M43 coordinate candidates. Source:
`PR333_M47_Actual_S3_Source_Joins_2026-12-02.zip`, SHA-256
`abc84d77bac5741f8289c3501e6d4db0f05f2b285c467c42460b405fdc45ab22`. -/
noncomputable section
open Module Matrix Finset Submodule LinearMap OrthonormalBasis
open scoped InnerProductSpace Matrix BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {n : ℕ}
variable (b : OrthonormalBasis (Fin n) ℂ W)

def m47Coord : W ≃ₗ[ℂ] (Fin n → ℂ) := b.toBasis.equivFun
def m47Matrix (T : End ℂ W) : Matrix (Fin n) (Fin n) ℂ := T.toMatrix b.toBasis b.toBasis

theorem m47_coord_apply (x : W) (i : Fin n) : m47Coord b x i=⟪b i,x⟫_ℂ := by
  simp [m47Coord, OrthonormalBasis.repr_apply_apply]

theorem m47_coord_inner (x y : W) : (∑ i,star (m47Coord b x i)*m47Coord b y i)=⟪x,y⟫_ℂ := by
  simp_rw [m47_coord_apply]
  calc
    _ = ∑ i, ⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro i _
      change (starRingEnd ℂ) ⟪b i, x⟫_ℂ * _ = _
      rw [inner_conj_symm]
    _ = _ := b.sum_inner_mul_inner x y

theorem m47_coord_norm (x : W) : ∑ i,‖m47Coord b x i‖^2=‖x‖^2 := by
  simp_rw [m47_coord_apply]
  exact b.sum_sq_norm_inner_right x

theorem m47_matrix_entry (T : End ℂ W) (i j : Fin n) :
    m47Matrix b T i j=⟪b i,T (b j)⟫_ℂ := by
  simp [m47Matrix,LinearMap.toMatrix_apply,OrthonormalBasis.repr_apply_apply]

theorem m47_matrix_action (T : End ℂ W) (x : W) :
    (m47Matrix b T).mulVecLin (m47Coord b x)=m47Coord b (T x) := by
  have hrepr (y : W) : m47Coord b y = ⇑(b.toBasis.repr y) := by
    exact Module.Basis.equivFun_apply b.toBasis y
  rw [Matrix.mulVecLin_apply, hrepr x, hrepr (T x)]
  exact LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T x

theorem m47_matrix_mul (S T : End ℂ W) :
    m47Matrix b (S*T)=m47Matrix b S*m47Matrix b T := by
  exact LinearMap.toMatrix_mul b.toBasis S T

theorem m47_matrix_one : m47Matrix b (1 : End ℂ W)=1 := by simp [m47Matrix]

theorem m47_matrix_adjoint (T : End ℂ W) :
    (m47Matrix b T)ᴴ=m47Matrix b T.adjoint := by
  ext i j
  simp only [Matrix.conjTranspose_apply,m47_matrix_entry,LinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _

variable {G : Type*} [Group G]

theorem m47_rep_inverse (rho : G →* End ℂ W) (g : G) (x : W) : rho g (rho g⁻¹ x)=x := by
  rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

theorem m47_rep_adjoint (rho : G →* End ℂ W)
    (hU : ∀ g x y,⟪rho g x,rho g y⟫_ℂ=⟪x,y⟫_ℂ) (g : G) :
    (rho g).adjoint=rho g⁻¹ := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.adjoint_inner_right]
  simpa only [m47_rep_inverse rho] using hU g y (rho g⁻¹ x)

theorem m47_matrix_unitary (rho : G →* End ℂ W)
    (hU : ∀ g x y,⟪rho g x,rho g y⟫_ℂ=⟪x,y⟫_ℂ) (g : G) :
    (m47Matrix b (rho g))ᴴ*m47Matrix b (rho g)=1 ∧
      m47Matrix b (rho g)*(m47Matrix b (rho g))ᴴ=1 := by
  constructor
  · rw [m47_matrix_adjoint,m47_rep_adjoint rho hU,←m47_matrix_mul,
        ←map_mul,inv_mul_cancel,map_one,m47_matrix_one]
  · rw [m47_matrix_adjoint,m47_rep_adjoint rho hU,←m47_matrix_mul,
        ←map_mul,mul_inv_cancel,map_one,m47_matrix_one]

/-- Orthogonal projection onto the actual mapped submodule in algebraic coordinates. -/
theorem m47_matrix_projection (F : Submodule ℂ W) :
    IsRangeProjection (m47Matrix b F.starProjection.toLinearMap) (F.map (m47Coord b).toLinearMap) := by
  let P := F.starProjection.toLinearMap
  refine ⟨?_,?_,?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply,m47_matrix_entry]
    change (starRingEnd ℂ) ⟪b j, F.starProjection (b i)⟫_ℂ =
      ⟪b i, F.starProjection (b j)⟫_ℂ
    rw [inner_conj_symm, F.inner_starProjection_left_eq_right]
  · rw [←m47_matrix_mul]
    congr 1
    ext x
    exact F.starProjection_eq_self_iff.mpr (F.starProjection_apply_mem x)
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := (m47Coord b).surjective x
      rw [m47_matrix_action]
      exact ⟨P z,F.starProjection_apply_mem z,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨m47Coord b z,?_⟩
      rw [m47_matrix_action]
      exact congrArg (m47Coord b) (F.starProjection_eq_self_iff.mpr hz)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
