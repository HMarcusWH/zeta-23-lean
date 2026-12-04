import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CoordinateDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43EigenGroupingDefs
import Zeta23Arithmetic.Research.Step4Compression.S3.IsotypicDefinitions

/-! M43: exact orthonormal coordinates, unitary matrices, invariant masks
and projection covariance. The Pi carrier is used algebraically only;
no Pi sup norm is substituted for the physical Hilbert norm. Uncompiled. -/
noncomputable section
open Module Matrix Finset Submodule LinearMap OrthonormalBasis
open scoped InnerProductSpace Matrix BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {n : ℕ}
variable (b : OrthonormalBasis (Fin n) ℂ W)

theorem m43_coord_apply (x : W) (i : Fin n) : m43Coord b x i=⟪b i,x⟫_ℂ := by
  simp [m43Coord,Module.Basis.equivFun_apply,OrthonormalBasis.repr_apply_apply]

theorem m43_coord_inner (x y : W) : (∑ i,star (m43Coord b x i)*m43Coord b y i)=⟪x,y⟫_ℂ := by
  calc
    _ = ∑ i, ⟪x, b i⟫_ℂ * ⟪b i, y⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [m43_coord_apply, ← starRingEnd_apply, inner_conj_symm]
    _ = _ := b.sum_inner_mul_inner x y

theorem m43_coord_norm (x : W) : ∑ i,‖m43Coord b x i‖^2=‖x‖^2 := by
  simp_rw [m43_coord_apply]
  exact b.sum_sq_norm_inner_right x

theorem m43_matrix_entry (T : End ℂ W) (i j : Fin n) :
    m43Matrix b T i j=⟪b i,T (b j)⟫_ℂ := by
  simp [m43Matrix,LinearMap.toMatrix_apply,OrthonormalBasis.repr_apply_apply]

theorem m43_matrix_action (T : End ℂ W) (x : W) :
    (m43Matrix b T).mulVecLin (m43Coord b x)=m43Coord b (T x) := by
  change (T.toMatrix b.toBasis b.toBasis).mulVecLin (b.toBasis.equivFun x) =
    b.toBasis.equivFun (T x)
  rw [Matrix.mulVecLin_apply, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  exact LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T x

theorem m43_matrix_mul (S T : End ℂ W) :
    m43Matrix b (S*T)=m43Matrix b S*m43Matrix b T := by
  exact LinearMap.toMatrix_mul b.toBasis S T

theorem m43_matrix_one : m43Matrix b (1 : End ℂ W)=1 := by simp [m43Matrix]

theorem m43_matrix_adjoint (T : End ℂ W) :
    (m43Matrix b T)ᴴ=m43Matrix b T.adjoint := by
  ext i j
  simp only [Matrix.conjTranspose_apply,m43_matrix_entry,LinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _

variable {G : Type*} [Group G]

theorem m43_rep_inverse (rho : G →* End ℂ W) (g : G) (x : W) : rho g (rho g⁻¹ x)=x := by
  rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

theorem m43_rep_adjoint (rho : G →* End ℂ W)
    (hU : ∀ g x y,⟪rho g x,rho g y⟫_ℂ=⟪x,y⟫_ℂ) (g : G) :
    (rho g).adjoint=rho g⁻¹ := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.adjoint_inner_right]
  simpa only [m43_rep_inverse rho] using hU g y (rho g⁻¹ x)

theorem m43_matrix_unitary (rho : G →* End ℂ W)
    (hU : ∀ g x y,⟪rho g x,rho g y⟫_ℂ=⟪x,y⟫_ℂ) (g : G) :
    (m43Matrix b (rho g))ᴴ*m43Matrix b (rho g)=1 ∧
      m43Matrix b (rho g)*(m43Matrix b (rho g))ᴴ=1 := by
  constructor
  · rw [m43_matrix_adjoint,m43_rep_adjoint rho hU,←m43_matrix_mul,
        ←map_mul,inv_mul_cancel,map_one,m43_matrix_one]
  · rw [m43_matrix_adjoint,m43_rep_adjoint rho hU,←m43_matrix_mul,
        ←map_mul,mul_inv_cancel,map_one,m43_matrix_one]

/-- Orthogonal projection onto the actual mapped submodule in algebraic coordinates. -/
theorem m43_matrix_projection (F : Submodule ℂ W) :
    IsRangeProjection (m43Matrix b F.starProjection.toLinearMap) (F.map (m43Coord b).toLinearMap) := by
  let P := F.starProjection.toLinearMap
  refine ⟨?_,?_,?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply,m43_matrix_entry]
    change (starRingEnd ℂ) ⟪b j, F.starProjection (b i)⟫_ℂ =
      ⟪b i, F.starProjection (b j)⟫_ℂ
    rw [inner_conj_symm, F.inner_starProjection_left_eq_right]
  · rw [←m43_matrix_mul]
    congr 1
    ext x
    exact F.starProjection_eq_self_iff.mpr (F.starProjection_apply_mem x)
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := (m43Coord b).surjective x
      rw [m43_matrix_action]
      exact ⟨P z,F.starProjection_apply_mem z,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨m43Coord b z,?_⟩
      rw [m43_matrix_action]
      exact congrArg (fun w : W => m43Coord b w) (F.starProjection_eq_self_iff.mpr hz)

/-- The actual matrix of an invariant copy projection is its basis mask. -/
theorem m43_matrix_mask (F : Submodule ℂ W) (I : Finset (Fin n))
    (hmem : ∀ j∈I,b j∈F) (horth : ∀ j∉I,b j∈Fᗮ) :
    m43Matrix b F.starProjection.toLinearMap=Matrix.diagonal (fun j=>if j∈I then (1:ℂ) else 0) := by
  classical
  ext i j
  rw [m43_matrix_entry,Matrix.diagonal_apply]
  by_cases hj : j∈I
  · have H := F.starProjection_eq_self_iff.mpr (hmem j hj)
    change ⟪b i,F.starProjection (b j)⟫_ℂ = _
    rw [H,orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : i=j <;> simp [h,hj]
  · have H : F.starProjection (b j)=0 := by
      apply F.eq_starProjection_of_mem_of_inner_eq_zero (F.zero_mem)
      intro w hw
      simpa only [sub_zero] using (F.mem_orthogonal' (b j)).mp (horth j hj) w hw
    change ⟪b i,F.starProjection (b j)⟫_ℂ = _
    rw [H]
    by_cases h : i=j <;> simp [h,hj]

/-- No spurious block splitting: coordinate invariance pulls back through
an actual basis equivalence to invariance of the actual copy. -/
theorem m43_matrix_irreducible {G0 : Type} [Group G0] (rho : G0 →* End ℂ W)
    (hi : ∀ F : Submodule ℂ W,M35Invariant rho F→F=⊥∨F=⊤) :
    MatrixIrreducible (fun g=>m43Matrix b (rho g)) := by
  intro F hF
  let J := F.comap (m43Coord b).toLinearMap
  have hJ : M35Invariant rho J := by
    intro g x hx
    change m43Coord b (rho g x)∈F
    rw [←m43_matrix_action]
    exact hF g _ hx
  rcases hi J hJ with h|h
  · left
    apply bot_unique
    intro y hy
    obtain ⟨x,rfl⟩ := (m43Coord b).surjective y
    have hx : x∈J := hy
    rw [h,Submodule.mem_bot] at hx
    simp [hx]
  · right
    apply top_unique
    intro y hy
    obtain ⟨x,rfl⟩ := (m43Coord b).surjective y
    have hx : x∈J := by rw [h]; trivial
    exact hx

/-- Coordinate equivalence between distinct types would yield an actual
linear intertwiner, contradicting the quotient partition. -/
theorem m43_matrix_inequivalent {G0 : Type} [Group G0]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] {k : ℕ} (a : OrthonormalBasis (Fin k) ℂ Y)
    (rho : G0 →* End ℂ W) (sig : G0 →* End ℂ Y)
    (hne : ¬M43Equivalent sig rho) :
    MatrixInequivalent (fun g=>m43Matrix b (rho g)) (fun g=>m43Matrix a (sig g)) := by
  rintro ⟨L,hL⟩
  apply hne
  refine ⟨(m43Coord a).trans (L.trans (m43Coord b).symm),?_⟩
  intro g x
  apply (m43Coord b).injective
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rw [←m43_matrix_action a (sig g),←m43_matrix_action b (rho g)]
  simpa only [LinearEquiv.apply_symm_apply] using (hL g (m43Coord a x)).symm

/-- Exact spectral formula in a single orthonormal eigenbasis. -/
theorem m43_matrix_eigen_diagonal (A : End ℂ W) (v : Fin n → ℝ)
    (hA : ∀ i,A (b i)=(v i:ℂ) • b i) :
    m43Matrix b A=Matrix.diagonal (fun i=>(v i:ℂ)) := by
  classical
  ext i j
  rw [m43_matrix_entry,hA,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,Matrix.diagonal_apply]
  by_cases h : i=j <;> simp [h]

theorem m43_diagonal_energy (A : End ℂ W) (v : Fin n → ℝ)
    (hA : ∀ i,A (b i)=(v i:ℂ) • b i) (x : W) :
    (⟪A x,x⟫_ℂ).re=∑ i,v i*‖m43Coord b x i‖^2 := by
  have h := m43_matrix_action b A x
  rw [m43_matrix_eigen_diagonal b A v hA] at h
  have hi (i : Fin n) : m43Coord b (A x) i=(v i:ℂ)*m43Coord b x i := by
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal] using (congrFun h i).symm
  rw [←m43_coord_inner b (A x) x,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  simp only [hi, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [mul_comm ((starRingEnd ℂ) (m43Coord b x i)) (v i : ℂ), mul_assoc,
    Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
