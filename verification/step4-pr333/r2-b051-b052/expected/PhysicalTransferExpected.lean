import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix

/-! Independent literal bridge expectations. Candidate aliases are not imported.
The source lattice, ramified comap, actual physical map and twist order are literal.
Retained arithmetic attribution: Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0. -/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace R2B051B052Expected
open Zeta23Arithmetic.Research.Step4Compression.Continuation

def markedPhysicalIntegral : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (s : D.G)
    {φ : D.ramifiedColumns},
    (φ : D.Column) ∈ Data.integralColumns.map
        ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
      (p : embValRing)^D.jetCeil p • Data.integralColumns →
    D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) ∈ integralForms ι

def markedPhysicalDepth : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (s : D.G) (φ : D.ramifiedColumns)
    (hφ : (φ : D.Column) ∈ (Data.integralColumns (D := D) :
      Submodule embValRing D.Column)),
    let S : Submodule embValRing D.Column :=
      Data.integralColumns.map ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
        (p : embValRing)^D.jetCeil p • Data.integralColumns
    let K := S.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let f := (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)
    ∃ e : ℕ, e ≤ D.jetCeil p ∧ (p : embValRing)^e • φ ∈ K ⊔ f.ker ∧
      (∀ j < e, (p : embValRing)^j • φ ∉ K ⊔ f.ker) ∧
      ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^e • (((q : ℂ) • D.projectedPoincare s) φ))
          ∈ integralForms ι

def markedFamilyPivotMatrix : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2
      (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified),
    ∃ v : Fin n → ℕ, (∀ i, v i ≤ D.jetCeil p) ∧
      (∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ i, D.Θ ϑ ((p : embValRing)^(v i) • y i) ∈ integralForms ι) ∧
      ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∃ J : Finset (Fin n),
          (∀ i ∈ J, D.Θ ϑ (y i) ∉ integralForms ι) ∧
          LinearIndependent ℂ (fun j : J => y j) ∧
          ∃ A : Matrix (Fin n) (Fin n) embValRing,
            A.det = (p : embValRing)^(∑ j : J, min (v j) (D.m48ProjectedClearance p)) ∧
            Real.exp (-((∑ j : J, min (v j) (D.m48ProjectedClearance p) : ℕ) : ℝ)
              * Real.log (p : ℝ)) ≤ ‖ιₚ A.det‖ ∧
            ∀ i, D.Θ ϑ (∑ k, A i k • y k) ∈ integralForms ι

def selectedMarkedPivotMatrix : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ (m48ExceptionalPlaces D).erase D.N),
    ∃ v : Fin w.n → ℕ, (∀ i, v i ≤ D.jetCeil p) ∧
      (∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ i, D.Θ ϑ ((p : embValRing)^(v i) • w.y i) ∈ integralForms ι) ∧
      ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∃ J : Finset (Fin w.n),
          (∀ i ∈ J, D.Θ ϑ (w.y i) ∉ integralForms ι) ∧
          LinearIndependent ℂ (fun j : J => w.y j) ∧
          ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
            A.det = (p : embValRing)^(∑ j : J, min (v j) (D.m48ProjectedClearance p)) ∧
            Real.exp (-((∑ j : J, min (v j) (D.m48ProjectedClearance p) : ℕ) : ℝ)
              * Real.log (p : ℝ)) ≤ ‖ιₚ A.det‖ ∧
            ∀ i, D.Θ ϑ (∑ k, A i k • w.y k) ∈ integralForms ι

end R2B051B052Expected
