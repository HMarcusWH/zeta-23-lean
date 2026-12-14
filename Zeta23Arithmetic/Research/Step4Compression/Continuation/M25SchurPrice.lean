/-
M25 research candidate, uncompiled. Source covolume and determinant
primitives: Alpöge / Claude / Anthropic, upstream lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
The new deduction uses the exact prefix determinant, not a division by an
upper bound. All actual conjugate pairing matrices remain source-defined.
-/
import Zeta23Arithmetic.Research.Step4Compression.S4Q.ActualCovolume

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- As in S4Q.ActualCovolume, align only the finite equality instance of the determinant. -/
private theorem m25_det_eq_classical {ι : Type*} [Fintype ι]
    (dec : DecidableEq ι) (M : Matrix ι ι ℂ) :
    @Matrix.det ι dec _ ℂ _ M = @Matrix.det ι (Classical.decEq ι) _ ℂ _ M := by
  rw [Subsingleton.elim dec (Classical.decEq ι)]

/-- The nonzero prefix permits Fischer cancellation. Use the actual prefix
covolume at this embedding as the local logarithmic bound. No uniform
lower bound on that determinant or new orthogonal basis is required. -/
theorem m25_schur_price_of_complement_norms (P : Parameters) (D : Data P)
    (n k : ℕ) (y : Fin n → D.rows) (z : Fin k → D.rows) (β : ℝ)
    (hz : ∀ σ a, (D.Θ 1 (z a)).normSqAt σ ≤ exp β) :
    ∀ σ,
      let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ z)) (fun _=>σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det ≠ 0 → ‖(C-Bᴴ*A⁻¹*B).det‖ ≤ exp ((k:ℝ)*β) := by
  intro σ
  dsimp only
  let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ z)) (fun _=>σ)
  let A := F.toBlocks₁₁
  let B := F.toBlocks₁₂
  let C := F.toBlocks₂₂
  change A.det ≠ 0 → ‖(C-Bᴴ*A⁻¹*B).det‖ ≤ exp ((k:ℝ)*β)
  intro ha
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
  have hprefix : A=pairingMatrix (D.Θ 1 ∘ y) (fun _=>σ) := by
    ext i l
    rfl
  have hpos : 0<‖A.det‖ := norm_pos_iff.mpr ha
  have hy : covolumeSq (D.Θ 1 ∘ y) σ≤exp (log ‖A.det‖) := by
    rw [Real.exp_log hpos, hprefix] <;> exact le_rfl
  have hf : ‖F.det‖≤exp (log ‖A.det‖ + (k:ℝ)*β) := by
    change covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ z)) σ≤_
    rw [show D.Θ 1 ∘ (y ⊕ᵥ z)=(D.Θ 1 ∘ y) ⊕ᵥ (D.Θ 1 ∘ z) from (Sum.comp_elim ..)]
    exact covolumeSq_elim_le (hz σ) hy
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha)
  letI : Invertible A := Classical.choice hunit.nonempty_invertible
  have hdet : F.det=A.det*(C-Bᴴ*A⁻¹*B).det := by
    rw [← hblocks]
    simpa only [Matrix.invOf_eq_nonsing_inv, m25_det_eq_classical] using
      S4Q.gram_block_schur_quotient_det_algebraic A B Bᴴ C
  rw [hdet,norm_mul,Real.exp_add,Real.exp_log hpos] at hf
  exact le_of_mul_le_mul_left hf hpos

end Zeta23Arithmetic.Research.Step4Compression.Continuation
