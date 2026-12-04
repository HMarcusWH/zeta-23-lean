import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CommonBasisDefs

/-! M43: transport one orthonormal basis per irreducible type to all
of its actual copies. The resulting single basis diagonalizes A. -/
noncomputable section
open Module Submodule Finset LinearMap OrthonormalBasis
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {G W J : Type*} [Group G] [Fintype J] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : J → Submodule ℂ W} {R : ∀ j,G →* End ℂ (F j)}
variable (B : M43Grouping F R)

/-- The basis vectors of different copies are genuinely orthogonal; those
of one copy use its actual unitary identification. -/
theorem m43_vectors_orthonormal
    (horth : ∀ j k,j≠k → F j≤(F k)ᗮ) : Orthonormal ℂ (m43Vector B) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨b,v,i⟩ ⟨c,w,k⟩
  by_cases h : (⟨b,i⟩ : Σ b : Fin B.r,Fin (B.m b))=⟨c,k⟩
  · cases h
    let e : OrthonormalBasis (Fin (m43Dim B b)) ℂ (F (B.rep b)) :=
      stdOrthonormalBasis ℂ (F (B.rep b))
    change ⟪B.iso b i (e v), B.iso b i (e w)⟫_ℂ = _
    rw [(B.iso b i).inner_map_map, orthonormal_iff_ite.mp e.orthonormal]
    simp
  · have hj : B.copies ⟨b,i⟩≠B.copies ⟨c,k⟩ := fun H=>h (B.copies.injective H)
    have hx : m43Vector B ⟨b,v,i⟩ ∈ F (B.copies ⟨b,i⟩) := by exact (B.iso b i _).2
    have hy : m43Vector B ⟨c,w,k⟩ ∈ F (B.copies ⟨c,k⟩) := by exact (B.iso c k _).2
    have hne : (⟨b,v,i⟩ : M43Labels B)≠⟨c,w,k⟩ := by
      intro H; apply h; exact congrArg (fun a : M43Labels B=> (⟨a.1,a.2.2⟩ : Σ b : Fin B.r,Fin (B.m b))) H
    rw [if_neg hne]
    have H := horth _ _ (Ne.symm hj) hy _ hx
    exact H

/-- The collected vectors span every actual copy and hence the carrier. -/
theorem m43_vectors_span (hspan : (⨆ j,F j)=⊤) :
    ⊤ ≤ Submodule.span ℂ (Set.range (m43Vector B)) := by
  let K := Submodule.span ℂ (Set.range (m43Vector B))
  rw [←hspan]
  apply iSup_le
  intro j x hx
  obtain ⟨⟨b,i⟩,rfl⟩ := B.copies.surjective j
  let y : F (B.copies ⟨b,i⟩) := ⟨x,hx⟩
  let L : F (B.rep b) →ₗ[ℂ] W := (F (B.copies ⟨b,i⟩)).subtype.comp (B.iso b i).toLinearMap
  let z := (B.iso b i).symm y
  let e : OrthonormalBasis (Fin (m43Dim B b)) ℂ (F (B.rep b)) :=
    stdOrthonormalBasis ℂ (F (B.rep b))
  have hz : L z = x := by simp [L,z,y]
  have he : x=∑ v : Fin (m43Dim B b), e.repr z v • m43Vector B ⟨b,v,i⟩ := by
    calc
      x = L z := hz.symm
      _ = L (∑ v, e.repr z v • e v) := congrArg L (e.sum_repr z).symm
      _ = ∑ v, e.repr z v • L (e v) := by simp only [map_sum,map_smul]
      _ = ∑ v, e.repr z v • m43Vector B ⟨b,v,i⟩ := rfl
  rw [he]
  apply K.sum_mem
  intro v hv
  exact K.smul_mem _ (Submodule.subset_span ⟨⟨b,v,i⟩,rfl⟩)

/-- One basis of the whole physical carrier, with all multiplicities. -/
def m43Basis (horth : ∀ j k,j≠k → F j≤(F k)ᗮ)
    (hspan : (⨆ j,F j)=⊤) : OrthonormalBasis (M43Labels B) ℂ W :=
  OrthonormalBasis.mk (m43_vectors_orthonormal B horth) (m43_vectors_span B hspan)

/-- The scalar is the eigenvalue of the copy, not of its equivalence class. -/
lemma m43_vector_eigen (A : End ℂ W) (theta : J → ℝ)
    (hA : ∀ j x,x∈F j → A x=(theta j:ℂ) • x) (a : M43Labels B) :
    A (m43Vector B a)=(theta (m43Copy B a):ℂ) • m43Vector B a := by
  exact hA _ _ (B.iso a.1 a.2.2 _).2

/-- The local matrix entries repeat identically in all equivalent copies. -/
theorem m43_vector_block_entry (rho : G →* End ℂ W)
    (hR : ∀ j g (x : F j), (R j g x:W)=rho g x)
    (b : Fin B.r) (i : Fin (B.m b)) (g : G) (v w : Fin (m43Dim B b)) :
    ⟪m43Vector B ⟨b,v,i⟩,rho g (m43Vector B ⟨b,w,i⟩)⟫_ℂ =
      ⟪stdOrthonormalBasis ℂ (F (B.rep b)) v,
        R (B.rep b) g (stdOrthonormalBasis ℂ (F (B.rep b)) w)⟫_ℂ := by
  let e : OrthonormalBasis (Fin (m43Dim B b)) ℂ (F (B.rep b)) :=
    stdOrthonormalBasis ℂ (F (B.rep b))
  change ⟪(B.iso b i (e v) : W), rho g (B.iso b i (e w) : W)⟫_ℂ =
    ⟪e v, R (B.rep b) g (e w)⟫_ℂ
  rw [←hR (B.copies ⟨b,i⟩) g (B.iso b i (e w))]
  change ⟪B.iso b i (e v), R (B.copies ⟨b,i⟩) g (B.iso b i (e w))⟫_ℂ = _
  rw [←B.equivariant b i g (e w), (B.iso b i).inner_map_map]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
