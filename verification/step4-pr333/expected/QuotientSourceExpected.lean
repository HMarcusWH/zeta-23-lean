import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

noncomputable section
open Matrix Real Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Step4PR333Expected.QuotientSource

def AppendCovolume : Prop :=
  ∀ (P : Parameters) (D : Data P) (n k : ℕ)
    (y : Fin n → D.rows) (z : Fin k → D.rows) (V Q : ℝ),
    (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
    (∀ σ,
      let F := pairingMatrix (D.Θ 1 ∘ (y ⊕ᵥ z)) (fun _=>σ)
      let A := F.toBlocks₁₁
      let B := F.toBlocks₁₂
      let C := F.toBlocks₂₂
      A.det ≠ 0 → ‖(C-Bᴴ*A⁻¹*B).det‖ ≤ exp Q) →
    (∀ σ, covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ z)) σ ≤ exp (V+Q)) ∧
    (∀ σ : ℂ ≃+* ℂ, ‖σ (Matrix.gram ℂ (D.Θ 1 ∘ (y ⊕ᵥ z))).det‖ ≤ exp (V+Q))

end Step4PR333Expected.QuotientSource
