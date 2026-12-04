import Zeta23Arithmetic.Research.Step4Compression.S4Q.ActualCovolume
import Zeta23Arithmetic.New.Heights.OneDeterminant

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

/-- The original one-determinant input is fully exposed on the actual
source maps. One basis, one family and both local pairing recombinations
are retained; the quotient price changes only the uniform Gram bound. -/
theorem heightLe_volume_rows_of_quotient_receipt
    (P : Parameters) (D : Data P) (n k : ℕ)
    (y : Fin n→D.rows) (z : Fin k→D.rows) (V Q δ g : ℝ)
    (θ : PrimePadicIso→D.MFoldTwist) (γ : PrimePadicIso→ℂ)
    (e : ℕ→ℝ)
    (Λ : ∀ ι : PrimePadicIso, (ℂ→+*ℂ_[ι.1])→
      Set (LevelPlaces.LevelForm _ _ (D.lastLevelChar (θ ι)) D.columnsY (D.lastEntry D.m)))
    (hu : Function.Injective (D.Θ 1))
    (hi : LinearIndependent ℂ (y ⊕ᵥ z)) (hk : D.rowDim=n+k)
    (hV : ∀ σ,covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ z)) σ≤ exp (V+Q))
    (hγ0 : ∀ ι,γ ι≠0) (hγ : HeightLe g (fun ι=>(‖γ ι‖^2:)⁻¹))
    (he : ∀ U : Finset ℕ, ∑ l ∈ U,e l≤δ)
    (w : ∀ ι j,∀ x∈Λ ι (j.comp (starRingEnd ℂ)),∀ w∈Λ ι j,‖j ⟪x,w⟫_ℂ‖≤1)
    (l : ∀ ι j,∃ m : Matrix (Fin n⊕Fin k) (Fin n⊕Fin k) ℂ,
      exp (-e ι.1)*‖j (γ ι)‖^k≤‖j m.det‖ ∧
      ∀ i, ∑ l,m i l • D.Θ (θ ι) ((y ⊕ᵥ z) l)∈Λ ι j) :
    HeightLe (V+2*δ+Q+k*g) (fun ι=>D.𝔷 (θ ι)/D.𝔷 1) := by
  have hdim : finrank ℂ D.rows=Fintype.card (Fin n⊕Fin k) := by
    simpa [Data.rowDim] using hk
  have hGram : ∀ σ : ℂ ≃+* ℂ,
      ‖σ (Matrix.gram ℂ (D.Θ 1 ∘ (y ⊕ᵥ z))).det‖ ≤ exp (V + Q) := by
    intro σ
    exact norm_map_det_gram_le (y := D.Θ 1 ∘ (y ⊕ᵥ z)) (V := V + Q) (σ := σ) hV
  have hcost : V + 2 * δ + Q + k * g = V + Q + 2 * δ + k * g := by ring
  rw [hcost]
  unfold Data.𝔷
  exact one_determinant (Θ := D.MFoldTwist) (W := D.rows) (S := Fin n ⊕ Fin k)
    (θ := θ) (H := fun ϑ =>
      LevelPlaces.LevelForm _ _ (D.lastLevelChar ϑ) D.columnsY (D.lastEntry D.m))
    (o := (1 : D.MFoldTwist)) (x := y ⊕ᵥ z) (α := V + Q) (δ := δ) (g := g) (γ := γ) (e := e)
    D.Θ hu hi hdim hGram hγ0 hγ he Λ k w l

end Zeta23Arithmetic.Research.Step4Compression.S4Q
