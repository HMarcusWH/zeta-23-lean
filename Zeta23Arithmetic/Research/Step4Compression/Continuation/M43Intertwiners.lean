import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43EigenCopies

/-! M43: linear equivalence and unitary equivalence of genuine finite
irreducible copies agree. No use of the average eigenvalue to group copies. -/
noncomputable section
open Module Submodule LinearMap
open scoped InnerProductSpace
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {G X Y : Type*} [Group G]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]

/-- On an irreducible unitary copy the Gram of any intertwining linear
isomorphism is a strictly positive scalar. -/
theorem m43_intertwiner_gram_scalar (r : G →* End ℂ X) (s : G →* End ℂ Y)
    (hr : ∀ g x y,⟪r g x,r g y⟫_ℂ=⟪x,y⟫_ℂ)
    (hs : ∀ g x y,⟪s g x,s g y⟫_ℂ=⟪x,y⟫_ℂ)
    (hi : ∀ F : Submodule ℂ X,M35Invariant r F → F=⊥ ∨ F=⊤)
    (hd : 0<finrank ℂ X) (L : X ≃ₗ[ℂ] Y) (hL : ∀ g x,L (r g x)=s g (L x)) :
    ∃ t : ℝ,0<t ∧ ∀ x, L.toLinearMap.adjoint (L x)=(t:ℂ) • x := by
  let A : End ℂ X := L.toLinearMap.adjoint ∘ₗ L.toLinearMap
  have hA : A.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self _
  have hcomm (g : G) : A*r g=r g*A := by
    ext x
    apply ext_inner_left ℂ
    intro y
    let z := r g⁻¹ y
    have hz : r g z=y := by
      dsimp [z]
      rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
    rw [←hz]
    change ⟪r g z,A (r g x)⟫_ℂ=⟪r g z,r g (A x)⟫_ℂ
    rw [hr]
    simp only [A,LinearMap.comp_apply,LinearMap.adjoint_inner_right,LinearEquiv.coe_coe]
    rw [hL g z, hL g x, hs]
  let i : Fin (finrank ℂ X) := ⟨0,hd⟩
  let t := hA.eigenvalues rfl i
  let x := hA.eigenvectorBasis rfl i
  have he : A x=(t:ℂ) • x := hA.apply_eigenvectorBasis rfl i
  have hnorm : ‖x‖=1 := (hA.eigenvectorBasis rfl).orthonormal.1 i
  have hx : x≠0 := by intro h; simp [h] at hnorm
  have htop : A.eigenspace (t:ℂ)=⊤ := by
    rcases hi _ (m35_eigenspace_invariant r A hcomm (t:ℂ)) with hb|ht
    · have hmem := Module.End.mem_eigenspace_iff.mpr he
      rw [hb,Submodule.mem_bot] at hmem
      exact False.elim (hx hmem)
    · exact ht
  have hnormL : ‖L x‖^2=t := by
    calc
      ‖L x‖ ^ 2 = (⟪L.toLinearMap x, L x⟫_ℂ).re :=
        norm_sq_eq_re_inner (𝕜 := ℂ) (L x)
      _ = (⟪x, A x⟫_ℂ).re :=
        congrArg Complex.re (LinearMap.adjoint_inner_right L.toLinearMap x (L x)).symm
      _ = t := by
        rw [he, inner_smul_right]
        have hxx : ⟪x, x⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hnorm]
          norm_num
        rw [hxx, mul_one, Complex.ofReal_re]
  refine ⟨t,?_,?_⟩
  · rw [←hnormL]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fun h => hx (L.injective (by simpa using h))))
  · intro y
    have hm : y∈A.eigenspace (t:ℂ) := by rw [htop]; trivial
    exact Module.End.mem_eigenspace_iff.mp hm

/-- Normalize the actual intertwiner, never an arbitrarily chosen
isometry between equally sized vector spaces. -/
theorem m43_unitary_intertwiner (r : G →* End ℂ X) (s : G →* End ℂ Y)
    (hr : ∀ g x y,⟪r g x,r g y⟫_ℂ=⟪x,y⟫_ℂ)
    (hs : ∀ g x y,⟪s g x,s g y⟫_ℂ=⟪x,y⟫_ℂ)
    (hi : ∀ F : Submodule ℂ X,M35Invariant r F → F=⊥ ∨ F=⊤)
    (hd : 0<finrank ℂ X) (h : M43Equivalent r s) :
    ∃ U : X ≃ₗᵢ[ℂ] Y,∀ g x,U (r g x)=s g (U x) := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨t,ht,hG⟩ := m43_intertwiner_gram_scalar r s hr hs hi hd L hL
  let k := Real.sqrt t
  have hk : 0<k := Real.sqrt_pos.2 ht
  have hnorm (x : X) : ‖L x‖=k*‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hk.le (norm_nonneg _))).mp
    rw [mul_pow,show k^2=t from Real.sq_sqrt ht.le]
    calc
      ‖L x‖ ^ 2 = (⟪L.toLinearMap x, L x⟫_ℂ).re :=
        norm_sq_eq_re_inner (𝕜 := ℂ) (L x)
      _ = (⟪x, L.toLinearMap.adjoint (L x)⟫_ℂ).re :=
        congrArg Complex.re (LinearMap.adjoint_inner_right L.toLinearMap x (L x)).symm
      _ = t * ‖x‖ ^ 2 := by
        rw [hG, inner_smul_right, Complex.re_ofReal_mul]
        exact congrArg (t * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  let f : X →ₗᵢ[ℂ] Y :=
    { toLinearMap := (↑k:ℂ)⁻¹ • L.toLinearMap
      norm_map' := by
        intro x
        simp [LinearMap.smul_apply,norm_smul,Complex.norm_real,abs_of_pos hk,hnorm,hk.ne'] }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨L.symm ((k:ℂ) • y),?_⟩
    have hk0 : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
    change (k:ℂ)⁻¹ • L (L.symm ((k:ℂ) • y))=y
    rw [L.apply_symm_apply,smul_smul,inv_mul_cancel₀ hk0,one_smul]
  refine ⟨LinearIsometryEquiv.ofSurjective f hsurj,?_⟩
  intro g x
  change (k:ℂ)⁻¹ • L (r g x)=s g ((k:ℂ)⁻¹ • L x)
  rw [hL,map_smul]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
