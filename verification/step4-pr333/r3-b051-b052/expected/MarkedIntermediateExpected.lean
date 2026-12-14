import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer

/-! Independently written literal R3 intermediate marked-layer expectations.
The candidate module is not imported. B051/B052, seesaw and projected-integrality
inputs retain Alpöge / Claude / Anthropic attribution and Apache-2.0 origin
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207. -/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace R3B051B052Expected

def markedIntermediatePhysical : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (a : ℕ) (ha : a ≤ D.jetCeil p) (s : D.G) {φ : D.ramifiedColumns},
    (φ : D.Column) ∈ Data.integralColumns.map
        ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
      (p : embValRing)^a • Data.integralColumns →
    ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
      D.Θ ϑ ((p : embValRing)^(D.jetCeil p - a) •
        (((q : ℂ) • D.projectedPoincare s) φ)) ∈ integralForms ι

def markedIntermediateFamilyMatrix : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (a : ℕ) (ha : a ≤ D.jetCeil p),
    ∃ l : ℕ,
      (l : ℝ) ≤ ((List.replicate D.m Λ.attach.toList).flatten.map fun u =>
        (128 * D.markExponent u.1 * (D.logB / (D.m * p)) +
          1 / D.x ^ 14 * a + D.x ^ 40) * finrank ℂ D.Column).sum ∧
      ∀ (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows),
        (∀ i, y i ∈ Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
          (↑t : Set D.G) D.integralRamified) →
        ∃ B : Matrix (Fin n) (Fin n) embValRing,
          B.det ∣ (p : embValRing)^(l * t.card) ∧
          ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm → ∀ i,
            D.Θ ϑ ((p : embValRing)^(D.jetCeil p - a) •
              (∑ k, B i k • y k)) ∈ integralForms ι

end R3B051B052Expected
