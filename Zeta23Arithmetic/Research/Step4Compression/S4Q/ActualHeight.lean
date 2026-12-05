import Zeta23Arithmetic.Research.Step4Compression.S4Q.ActualCovolume
import Zeta23Arithmetic.New.Heights.OneDeterminant

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

/-- Apply the determinant estimate on abstract Hilbert spaces. The volume
identity is checked at a variable twist before specializing to the two
members of the height ratio. -/
private theorem volume_ratio_of_gram
    {T W S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module.Finite ℂ W]
    {H : T → Type} [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℂ (H t)]
    [Fintype S] (u : ∀ t, W →ₗ[ℂ] H t) (volume : T → ℂ)
    (hvol : ∀ t, volume t = ((u t).normDet : ℂ) ^ 2)
    (o : T) (θ : PrimePadicIso → T) (x : S → W) (α δ g : ℝ) (k : ℕ)
    (γ : PrimePadicIso → ℂ) (e : ℕ → ℝ)
    (Λ : ∀ ι : PrimePadicIso, (ℂ →+* ℂ_[ι.1]) → Set (H (θ ι)))
    (hu : Function.Injective (u o)) (hi : LinearIndependent ℂ x)
    (hdim : finrank ℂ W = Fintype.card S)
    (hGram : ∀ σ : ℂ ≃+* ℂ, ‖σ (Matrix.gram ℂ (u o ∘ x)).det‖ ≤ exp α)
    (hγ0 : ∀ ι, γ ι ≠ 0) (hγ : HeightLe g (fun ι => (‖γ ι‖ ^ 2 :)⁻¹))
    (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (w : ∀ ι j, ∀ a ∈ Λ ι (j.comp (starRingEnd ℂ)), ∀ b ∈ Λ ι j, ‖j ⟪a,b⟫_ℂ‖ ≤ 1)
    (l : ∀ ι j, ∃ m : Matrix S S ℂ, exp (-e ι.1) * ‖j (γ ι)‖ ^ k ≤ ‖j m.det‖ ∧
      ∀ i, ∑ p, m i p • u (θ ι) (x p) ∈ Λ ι j) :
    HeightLe (α + 2 * δ + k * g) (fun ι => volume (θ ι) / volume o) := by
  simp only [hvol]
  exact one_determinant (θ := θ) (o := o) (x := x) (α := α) (δ := δ) (g := g)
    (γ := γ) (e := e) u hu hi hdim hGram hγ0 hγ he Λ k w l

/-- Reorder the scalar price while the Hilbert carriers are still abstract,
without repeating the concrete determinant instance elaboration. -/
private theorem volume_ratio_of_gram_price
    {T W S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module.Finite ℂ W]
    {H : T → Type} [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℂ (H t)]
    [Fintype S] (u : ∀ t, W →ₗ[ℂ] H t) (volume : T → ℂ)
    (hvol : ∀ t, volume t = ((u t).normDet : ℂ) ^ 2)
    (o : T) (θ : PrimePadicIso → T) (x : S → W) (V Q δ g : ℝ) (k : ℕ)
    (γ : PrimePadicIso → ℂ) (e : ℕ → ℝ)
    (Λ : ∀ ι : PrimePadicIso, (ℂ →+* ℂ_[ι.1]) → Set (H (θ ι)))
    (hu : Function.Injective (u o)) (hi : LinearIndependent ℂ x)
    (hdim : finrank ℂ W = Fintype.card S)
    (hGram : ∀ σ : ℂ ≃+* ℂ, ‖σ (Matrix.gram ℂ (u o ∘ x)).det‖ ≤ exp (V + Q))
    (hγ0 : ∀ ι, γ ι ≠ 0) (hγ : HeightLe g (fun ι => (‖γ ι‖ ^ 2 :)⁻¹))
    (he : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ)
    (w : ∀ ι j, ∀ a ∈ Λ ι (j.comp (starRingEnd ℂ)), ∀ b ∈ Λ ι j, ‖j ⟪a,b⟫_ℂ‖ ≤ 1)
    (l : ∀ ι j, ∃ m : Matrix S S ℂ, exp (-e ι.1) * ‖j (γ ι)‖ ^ k ≤ ‖j m.det‖ ∧
      ∀ i, ∑ p, m i p • u (θ ι) (x p) ∈ Λ ι j) :
    HeightLe (V + 2 * δ + Q + k * g) (fun ι => volume (θ ι) / volume o) := by
  have h : HeightLe (V + Q + 2 * δ + k * g) (fun ι => volume (θ ι) / volume o) :=
    volume_ratio_of_gram u volume hvol o θ x (V + Q) δ g k γ e Λ
      hu hi hdim hGram hγ0 hγ he w l
  exact h.mono (by linarith) (fun _ => le_rfl)

/-- Covolume is specific to the source level forms, not an arbitrary Hilbert
space. Check this Gram conversion once with a variable finite family. -/
private theorem actual_row_gram_bound (D : Data P) {S : Type} [Fintype S]
    (x : S → D.rows) (α : ℝ)
    (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ x) σ ≤ exp α) :
    ∀ σ : ℂ ≃+* ℂ, ‖σ (Matrix.gram ℂ (D.Θ 1 ∘ x)).det‖ ≤ exp α := by
  intro σ
  exact norm_map_det_gram_le (y := D.Θ 1 ∘ x) (V := α) (σ := σ) hV

/-- Check the exact defining volume identity at a variable twist, separately
from the concrete determinant application. No nonvanishing hypothesis is added. -/
private theorem actual_row_volume_eq (D : Data P) (t : D.MFoldTwist) :
    D.𝔷 t = ((LinearMap.normDet (𝕜 := ℂ) (U := ↥D.rows)
      (V := LevelPlaces.LevelForm _ _ (D.lastLevelChar t) D.columnsY (D.lastEntry D.m))
      (D.Θ t)) : ℂ) ^ 2 := rfl

-- The two prior public specializations exhausted the 4M heartbeat budget.
-- Keep the generic proof and all other declarations at the registered budget;
-- allow a bounded, declaration-local retry for the remaining concrete transport.
set_option maxHeartbeats 8000000 in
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
  have hdim : finrank ℂ D.rows = Fintype.card (Fin n ⊕ Fin k) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hk
  -- Elaborate the concrete target family and the row map separately.
  -- In particular, do not synthesize the determinant instances while
  -- simultaneously unifying every local pairing and Gram premise.
  let H (t : D.MFoldTwist) : Type :=
    LevelPlaces.LevelForm _ _ (D.lastLevelChar t) D.columnsY (D.lastEntry D.m)
  letI hNorm : ∀ t : D.MFoldTwist, NormedAddCommGroup (H t) := fun t => by
    dsimp only [H]
    infer_instance
  letI hInner : ∀ t : D.MFoldTwist, InnerProductSpace ℂ (H t) := fun t => by
    dsimp only [H]
    infer_instance
  let u : ∀ t : D.MFoldTwist, ↥D.rows →ₗ[ℂ] H t := fun t => D.Θ t
  let volume : D.MFoldTwist → ℂ := D.𝔷
  let x : Fin n ⊕ Fin k → D.rows := y ⊕ᵥ z
  have hvol : ∀ t, volume t =
      ((LinearMap.normDet (𝕜 := ℂ) (U := ↥D.rows) (V := H t) (u t)) : ℂ) ^ 2 := by
    intro t
    exact actual_row_volume_eq D t
  have hGram : ∀ σ : ℂ ≃+* ℂ, ‖σ (Matrix.gram ℂ (u 1 ∘ x)).det‖ ≤ exp (V + Q) := by
    exact actual_row_gram_bound D (y ⊕ᵥ z) (V + Q) hV
  change HeightLe (V + 2 * δ + Q + k * g) (fun ι => volume (θ ι) / volume 1)
  refine volume_ratio_of_gram_price
    (T := D.MFoldTwist) (W := ↥D.rows) (S := Fin n ⊕ Fin k) (H := H)
    u volume hvol 1 θ x V Q δ g k γ e Λ ?_ ?_ hdim hGram hγ0 hγ he ?_ ?_
  · exact hu
  · exact hi
  · exact w
  · exact l

end Zeta23Arithmetic.Research.Step4Compression.S4Q
