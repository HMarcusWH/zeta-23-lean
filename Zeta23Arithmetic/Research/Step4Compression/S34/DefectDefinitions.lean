import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
namespace Zeta23Arithmetic.Research.Step4Compression.S34

/-- Direct full-Gram price, not a quotient estimate. The same completion
and fit family precede all embeddings, and its actual determinant and
local recombination costs must fit the defect price. -/
def FullDefectCompletion (D : Data P) (n k : ℕ)
    (y : Fin n → D.rows) (V δ K J : ℝ) : Prop :=
  ∃ (z : Fin k → D.rows) (θ : PrimePadicIso → D.MFoldTwist)
    (γ : PrimePadicIso → ℂ) (e : ℕ → ℝ) (Q g : ℝ)
    (Λ : ∀ ι : PrimePadicIso, (ℂ →+* ℂ_[ι.1]) →
      Set (LevelPlaces.LevelForm _ _ (D.lastLevelChar (θ ι)) D.columnsY (D.lastEntry D.m))),
    Function.Injective (D.Θ 1) ∧ LinearIndependent ℂ (y ⊕ᵥ z) ∧
    D.rowDim = n+k ∧ D.IsFitFamily θ ∧
    D.𝔷 (1:D.MFoldTwist) ≠ 0 ∧ (∀ ι, D.𝔷 (θ ι) ≠ 0) ∧
    HeightLe (2*D.rowDim*(2*(D.logB*D.budget)-D.mainHeight))
      (fun ι=>D.𝔷 (1:D.MFoldTwist)^2/D.𝔷 (θ ι)^2) ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ (y ⊕ᵥ z)) σ ≤ exp (V+Q)) ∧
    Q+k*g ≤ k*K+J ∧
    (∀ ι, γ ι ≠ 0) ∧ HeightLe g (fun ι=>(‖γ ι‖^2:)⁻¹) ∧
    (∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ) ∧
    (∀ ι j, ∀ x∈Λ ι (j.comp (starRingEnd ℂ)), ∀ w∈Λ ι j, ‖j ⟪x,w⟫_ℂ‖ ≤ 1) ∧
    (∀ ι j, ∃ m : Matrix (Fin n⊕Fin k) (Fin n⊕Fin k) ℂ,
      exp (-e ι.1)*‖j (γ ι)‖^k ≤ ‖j m.det‖ ∧
      ∀ i, ∑ l,m i l • D.Θ (θ ι) ((y ⊕ᵥ z) l) ∈ Λ ι j)

def DefectHeightWitness (D : Data P) (n k : ℕ)
    (y : Fin n → D.rows) (V δ K J : ℝ) : Prop :=
  0<n ∧ n+k=D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
  V≤n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget) ∧
  FullDefectCompletion D n k y V δ K J

def FullDefectHeightSupply : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ K J : ℝ),
      DefectHeightWitness D n k y V δ K J

def FullDefectSupplier : Prop :=
  ∀ (P : Parameters) (D : Data P),
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ K J : ℝ),
      DefectHeightWitness D n k y V δ K J ∧
      (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+J+k*(K-D.mainHeight)≤
        n*(D.logB^2*D.budget)

def JointDefectReceipt (D : Data P) : Prop :=
  ∃ (μ r ε : ℝ), SourceCoverage D μ r ε ∧
    ∃ (t : Finset D.G) (n k : ℕ) (y : Fin n → D.rows) (V δ K J : ℝ),
      t.card ≤ Nat.ceil (log (1/ε)/μ) ∧
      DefectHeightWitness D n k y V δ K J ∧
      n = finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) ∧
      (∀ i, y i ∈ (⨆ s ∈ t, (D.projectedPoincare s).range)) ∧
      (D.rowDim:ℝ)-r-ε*D.rowDim ≤ n ∧
      δ ≤ t.card * finrank ℂ D.Column * D.budget ∧
      (r+ε*D.rowDim)*max
        (D.logB^2*D.budget+K-D.mainHeight-D.logB*D.budget) 0 +
        2*t.card*finrank ℂ D.Column*D.budget+J≤
        D.rowDim*(D.logB^2*D.budget-3*(D.logB*D.budget))

def JointDefectSupplier : Prop :=
  ∀ (P : Parameters) (D : Data P), JointDefectReceipt D

end Zeta23Arithmetic.Research.Step4Compression.S34
