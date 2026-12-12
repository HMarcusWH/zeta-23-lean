/-
PR #333, additive research candidate, uncompiled.
The local block-matrix and pairing construction adapts the retained source
New/Endgame/LongForms.lean and New/Heights/OneDeterminant.lean, attributed to
Levent Alpöge / Claude / Anthropic, lsernau/grh-lean,
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
No claim of independent proof of those arithmetic foundations.
No use of Data.crude_rows, Data.heightLe_volume_rows, Data.integral_forms_long,
Data.enough_forms, or an arithmetic upper/terminal as proof values.
The normalized-period complement and its all-embedding Schur price remain
explicit inputs of the candidate assembler.
-/
import Zeta23Arithmetic.Research.Step4Compression.S34.JointCompletion
import Zeta23Arithmetic.Research.Step4Compression.S34.DefectDefinitions

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters Data Space LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- The same quotient completion gives the full-Gram completion without a
second basis choice, a separate local twist, or a fresh height estimate. -/
theorem defect_completion_of_common_quotient
    (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows)
    (V δ Q g K J : ℝ)
    (h : FullQuotientCompletion D n k y V δ Q g)
    (hprice : Q+(k:ℝ)*g ≤ (k:ℝ)*K+J) :
    FullDefectCompletion D n k y V δ K J := by
  obtain ⟨z,θ,γ,e,Λ,hu,hi,hk,hfit,hz,hzθ,hrec,hy,hQ,hγ0,hγ,he,w,l⟩ := h
  have hfull := (S4Q.covolumeSq_append_le_of_quotient P D n k y z V Q hy hQ).1
  exact ⟨z,θ,γ,e,Q,g,Λ,hu,hi,hk,hfit,hz,hzθ,hrec,hy,hfull,hprice,hγ0,hγ,he,w,l⟩

/-- Actual source receipt assembly once the common complement is constructed.
The local recombinations are diag(U_j,gamma*I_k), separately for every j.
This is not a proof of the existence of z, theta, gamma, or the Schur price. -/
theorem quotient_completion_of_integral_complement
    (P : Parameters) (D : Data P) (n k : ℕ)
    (y : Fin n → D.rows) (z : Fin k → D.rows) (V δ Q g : ℝ)
    (θ : PrimePadicIso → D.MFoldTwist) (γ : PrimePadicIso → ℂ)
    (hi : LinearIndependent ℂ (y ⊕ᵥ z)) (hk : D.rowDim=n+k)
    (hfit : D.IsFitFamily θ) (hI : D.IndexLe y δ)
    (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)
    (hq : ∀ σ,
      let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ z)) (fun _=>σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det ≠ 0 → ‖(C-Bᴴ*A⁻¹*B).det‖ ≤ exp Q)
    (hγ0 : ∀ ι, γ ι ≠ 0)
    (hγ : HeightLe g (fun ι=>(‖γ ι‖^2:)⁻¹))
    (hz : ∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]) (a : Fin k),
      γ ι • D.Θ (θ ι) (z a) ∈ integralForms ⟨j⟩) :
    FullQuotientCompletion D n k y V δ Q g := by
  classical
  obtain ⟨e,he,hindex⟩ := hI
  obtain ⟨c,hc,hvol⟩ := D.volume_iota_eq_prod_liftVolume
  refine ⟨z,θ,γ,e,fun _ j => (integralForms ⟨j⟩).carrier,?_,hi,hk,hfit,
    (hvol 1).1,fun ι => (hvol (θ ι)).1,D.heightLe_volume_ratio_sq hfit,
    hy,hq,hγ0,hγ,he,?_,?_⟩
  · exact (D.iotaAtLevel_injective 1).comp Subtype.val_injective
  · intro ι j x a w b
    simpa using (norm_inner_le_one _ _ ⟨j⟩
      (fun g ↦ by erw [D.classAut_eq_bot_of_le_chosenLevel (Subgroup.map_mono fun _ h ↦
        funext fun _ ↦ (h (.inl _) ⟨⟩).2) (by bound [D.card_Y_le .refl])]) a b :)
  · intro ι j
    exact (hindex _ ⟨j⟩ _ (hfit.1 ι)).imp'
      ((algebraMap ..).mapMatrix · |>.fromBlocks 0 0 ((γ ι : ℂ) • 1))
      (fun _ ↦ .imp (by grw [·]; simp [← RingHom.map_det, -RingHom.mapMatrix_apply])
        (by simpa [Matrix.one_apply] using! And.intro · (hz ι j)))

end Zeta23Arithmetic.Research.Step4Compression.Continuation
