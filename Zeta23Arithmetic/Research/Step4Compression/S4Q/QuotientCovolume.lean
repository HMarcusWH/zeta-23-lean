import Mathlib

/-! Algebraic determinant factor, not yet the full Hilbert realization or
all-embedding completion. This helper is not the whole S4.Q01 contract. -/
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

theorem gram_block_schur_quotient_det_algebraic {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (D : Matrix n n ℂ) [Invertible A] :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * ⅟A * B).det :=
  Matrix.det_fromBlocks₁₁ A B C D


noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Nonsingular prefix: explicit orthogonal projector, residual Gram and
exact Schur factor. No integrality conclusion is inferred from projection. -/
theorem gram_block_schur_quotient_det
    (d n k : ℕ) (Y : Matrix (Fin d) (Fin n) ℂ)
    (Z : Matrix (Fin d) (Fin k) ℂ) [Invertible (Yᴴ*Y)] :
    let A := Yᴴ*Y
    let B := Yᴴ*Z
    let C := Zᴴ*Z
    let P := Y*A⁻¹*Yᴴ
    let S := C-Bᴴ*A⁻¹*B
    Pᴴ=P ∧ P*P=P ∧
    LinearMap.range P.mulVecLin=LinearMap.range Y.mulVecLin ∧
    S=((1-P)*Z)ᴴ*((1-P)*Z) ∧ S.PosSemidef ∧
    (fromBlocks A B Bᴴ C).det=A.det*S.det := by
  dsimp only
  let A := Yᴴ*Y
  let P := Y*A⁻¹*Yᴴ
  have hA : Aᴴ = A := by simp [A, Matrix.conjTranspose_mul]
  have hiA : A⁻¹ᴴ=A⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv,hA]
  have hAi : A*A⁻¹=1 := by rw [← Matrix.invOf_eq_nonsing_inv,mul_invOf_self]
  have hi : A⁻¹*A=1 := by rw [← Matrix.invOf_eq_nonsing_inv,invOf_mul_self]
  have hp : Pᴴ=P := by
    dsimp [P]
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hiA]
    simp [Matrix.mul_assoc]
  have hpy : P*Y=Y := calc
    _ = Y*(A⁻¹*A) := by simp [P,A,Matrix.mul_assoc]
    _ = Y := by rw [hi,Matrix.mul_one]
  have hpp : P*P=P := calc
    _ = (P*Y)*A⁻¹*Yᴴ := by simp [P,Matrix.mul_assoc]
    _ = P := by rw [hpy]
  have hr : LinearMap.range P.mulVecLin=LinearMap.range Y.mulVecLin := by
    apply le_antisymm
    · intro v hv
      rcases LinearMap.mem_range.mp hv with ⟨x,rfl⟩
      exact LinearMap.mem_range.mpr ⟨(A⁻¹*Yᴴ).mulVecLin x,by
        simp [P,Matrix.mulVecLin_mul,Matrix.mul_assoc]⟩
    · intro v hv
      rcases LinearMap.mem_range.mp hv with ⟨x,rfl⟩
      exact LinearMap.mem_range.mpr ⟨Y.mulVecLin x,by
        rw [← LinearMap.comp_apply,← Matrix.mulVecLin_mul,hpy]⟩
  have hq : (1-P)ᴴ*(1-P)=1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hp]
    calc
      _ = 1-P-P+P*P := by noncomm_ring
      _ = 1-P := by rw [hpp]; abel
  have hs : Zᴴ*Z-(Yᴴ*Z)ᴴ*A⁻¹*(Yᴴ*Z)=((1-P)*Z)ᴴ*((1-P)*Z) := by
    symm
    calc
      _ = Zᴴ*((1-P)ᴴ*(1-P))*Z := by
        simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = Zᴴ*(1-P)*Z := by rw [hq]
      _ = Zᴴ*Z-Zᴴ*P*Z := by simp [Matrix.mul_sub,Matrix.sub_mul]
      _ = _ := by
        simp [P,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hdet :
      (fromBlocks A (Yᴴ*Z) (Yᴴ*Z)ᴴ (Zᴴ*Z)).det =
        A.det*(Zᴴ*Z-(Yᴴ*Z)ᴴ*A⁻¹*(Yᴴ*Z)).det := by
    rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  exact ⟨hp,hpp,hr,hs,hs.symm ▸ Matrix.posSemidef_conjTranspose_mul_self _,hdet⟩

/-- If a PSD full matrix were nonsingular, its eigenvalues would all be
strictly positive. A principal submatrix would then be positive definite. -/
theorem psd_gram_singular_prefix_det_zero
    (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin k) ℂ) (C : Matrix (Fin k) (Fin k) ℂ)
    (h : (fromBlocks A B Bᴴ C).PosSemidef) (ha : A.det=0) :
    (fromBlocks A B Bᴴ C).det=0 := by
  classical
  by_contra hn
  let F := fromBlocks A B Bᴴ C
  have hF : F.PosSemidef := h
  have hpos : F.PosDef := hF.isHermitian.posDef_iff_eigenvalues_pos.mpr (by
    intro i
    have hi := hF.eigenvalues_nonneg i
    by_contra! hle
    have hz : hF.isHermitian.eigenvalues i=0 := le_antisymm hle hi
    apply hn
    change F.det=0
    rw [hF.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz]))
  have hprefix := hpos.submatrix
    (e := (Sum.inl : Fin n → Fin n ⊕ Fin k)) Sum.inl_injective
  have hEq : F.submatrix (Sum.inl : Fin n → Fin n ⊕ Fin k) Sum.inl = A := by
    ext i j
    rfl
  have hA : A.PosDef := hEq ▸ hprefix
  exact (ne_of_gt hA.det_pos) ha

/-- Spectral AM-GM with a separate empty-matrix branch. -/
theorem quotient_gram_det_le_trace_power
    (k : ℕ) (S : Matrix (Fin k) (Fin k) ℂ) (h : S.PosSemidef) :
    0≤S.det ∧ (k=0 → S.det=1) ∧
    (0<k → S.det.re ≤ (S.trace.re/(k:ℝ))^k) := by
  classical
  refine ⟨h.det_nonneg,?_,?_⟩
  · intro hk
    subst k
    simp [Matrix.det_isEmpty]
  · intro hk
    let eigs := h.isHermitian.eigenvalues
    have heigs_nonneg : ∀ i, 0≤eigs i := h.eigenvalues_nonneg
    have hn : (0:ℝ)<k := by exact_mod_cast hk
    have hp : 0≤∏ i : Fin k,eigs i := Finset.prod_nonneg fun i _=>heigs_nonneg i
    have hm : 0≤(∑ i : Fin k,eigs i)/(k:ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _=>heigs_nonneg i) hn.le
    have ham := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin k))
      (fun _=> (1:ℝ)) eigs (by simp) (by simpa using hn) (fun i _=>heigs_nonneg i)
    simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul, mul_one,one_mul] at ham
    have hprod := (Real.rpow_inv_le_iff_of_pos hp hm hn).mp ham
    rw [Real.rpow_natCast] at hprod
    have hd : S.det.re=∏ i : Fin k, eigs i := by
      rw [h.isHermitian.det_eq_prod_eigenvalues]
      exact (congrArg Complex.re
        (Complex.ofReal_prod (s := (Finset.univ : Finset (Fin k))) eigs).symm).trans
        (Complex.ofReal_re _)
    have ht : S.trace.re=∑ i : Fin k, eigs i := by
      rw [h.isHermitian.trace_eq_sum_eigenvalues]
      simp [eigs,Complex.re_sum]
    rw [hd,ht]
    exact hprod

end
end Zeta23Arithmetic.Research.Step4Compression.S4Q
