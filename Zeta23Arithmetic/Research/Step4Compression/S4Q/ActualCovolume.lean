import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S4Q.QuotientCovolume

noncomputable section
open Matrix Real Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

/-- The retained arithmetic definitions and the standalone Schur lemma
can choose different finite equality instances. Normalize only the
determinant applications when passing between them. -/
private theorem det_eq_classical {ι : Type*} [Fintype ι]
    (dec : DecidableEq ι) (M : Matrix ι ι ℂ) :
    @Matrix.det ι dec _ ℂ _ M = @Matrix.det ι (Classical.decEq ι) _ ℂ _ M := by
  rw [Subsingleton.elim dec (Classical.decEq ι)]


/-- One fixed actual completion, tested at every conjugate embedding. -/
theorem covolumeSq_append_le_of_quotient (P : Parameters) (D : Data P)
    (n k : ℕ) (y : Fin n → D.rows) (z : Fin k → D.rows) (V Q : ℝ)
    (hy : ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤ exp V)
    (hq : ∀ σ,
      let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ z)) (fun _=>σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det≠0 → ‖(C-Bᴴ*A⁻¹*B).det‖≤ exp Q) :
    (∀ σ,covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ z)) σ≤ exp (V+Q)) ∧
    (∀ σ : ℂ ≃+* ℂ, ‖σ (Matrix.gram ℂ (D.Θ 1 ∘ (y ⊕ᵥ z))).det‖≤ exp (V+Q)) := by
  have hfull (σ : ℂ ≃+* ℂ) : covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ z)) σ≤ exp (V+Q) := by
    let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ z)) (fun _=>σ)
    let A := F.toBlocks₁₁
    let B := F.toBlocks₁₂
    let C := F.toBlocks₂₂
    have hF : F.PosSemidef := posSemidef_pairingMatrix
    have hH : Fᴴ=F := hF.isHermitian
    have hc : F.toBlocks₂₁=Bᴴ := by
      ext i l
      have h := congrArg (fun M : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) ℂ =>
        M (Sum.inr i) (Sum.inl l)) hH
      simpa [B,Matrix.toBlocks₂₁,Matrix.toBlocks₁₂,Matrix.conjTranspose_apply] using h.symm
    have hblocks : fromBlocks A B Bᴴ C=F := by
      rw [← hc]
      exact Matrix.fromBlocks_toBlocks F
    have ha : A=pairingMatrix (D.Θ 1 ∘ y) (fun _=>σ) := by
      ext i l
      rfl
    have hA : ‖A.det‖≤ exp V := by simpa only [ha,covolumeSq] using hy σ
    change ‖F.det‖≤ exp (V+Q)
    by_cases hz : A.det=0
    · have hz' : @Matrix.det (Fin n) (instDecidableEqFin n) _ ℂ _ A = 0 := by
        simpa only [det_eq_classical] using hz
      have hzero := psd_gram_singular_prefix_det_zero n k A B C (hblocks.symm ▸ hF) hz'
      have hzero' : (fromBlocks A B Bᴴ C).det = 0 := by
        simpa only [det_eq_classical] using hzero
      rw [← hblocks,hzero',norm_zero]
      exact exp_nonneg _
    · have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hz)
      letI : Invertible A := Classical.choice hunit.nonempty_invertible
      have hdet : F.det=A.det*(C-Bᴴ*A⁻¹*B).det := by
        rw [← hblocks]
        simpa only [Matrix.invOf_eq_nonsing_inv, det_eq_classical] using
          gram_block_schur_quotient_det_algebraic A B Bᴴ C
      have hQ : ‖(C-Bᴴ*A⁻¹*B).det‖≤ exp Q := hq σ hz
      rw [hdet,norm_mul,Real.exp_add]
      exact mul_le_mul hA hQ (norm_nonneg _) (exp_nonneg _)
  exact ⟨hfull,fun σ=>norm_map_det_gram_le hfull⟩

end Zeta23Arithmetic.Research.Step4Compression.S4Q
