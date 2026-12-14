import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer

/-!
Literal expectations for the R3-02 follow-up: the full marked source has an
affordable actual physical quotient index at the retained local scale.

The candidate module is not imported. The exact source is the locally integral
ramified preimage, and the target intersects physical integrality over every
permitted multifold twist. One local exponent is chosen before translates and
caller families; one family matrix is chosen before twists. At a nonsplit p,
`allowedLoss p = 3 * loss p`, whose global logarithmic charge is already bounded
by `sum_allowedLoss_mul_log_le`. No maximum row depth is charged here.

Retained B051/B052, marked gauges, seesaw and projected-integrality attribution:
Alpöge / Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
-/

noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace R3B051B052FollowupExpected

def markedPhysicalQuotientIndex : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p),
    let M : Submodule embValRing D.ramifiedColumns :=
      Data.integralColumns.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let N : Submodule embValRing D.rows :=
      ⨅ (ϑ : D.MFoldTwist), ⨅ (_ : p.Coprime ϑ.levelNorm),
        (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    let f (s : D.G) : D.ramifiedColumns →ₗ[embValRing] D.rows :=
      (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)
    ∃ l : ℕ, (l : ℝ) ≤ D.allowedLoss p * finrank ℂ D.Column ∧
      ∀ t : Finset D.G,
        IndexDvd (span embValRing (Set.image2 (f ·) (↑t : Set D.G)
          (↑M : Set D.ramifiedColumns) ∪ (↑N : Set D.rows))) N
          ((p : embValRing)^(l * t.card))

def markedPhysicalFamilyMatrix : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p),
    ∃ l : ℕ, (l : ℝ) ≤ D.allowedLoss p * finrank ℂ D.Column ∧
      ∀ (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows),
        (∀ i, y i ∈ Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
          (↑t : Set D.G) D.integralRamified) →
        ∃ B : Matrix (Fin n) (Fin n) embValRing,
          B.det ∣ (p : embValRing)^(l * t.card) ∧
          ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm → ∀ i,
            D.Θ ϑ (∑ k, B i k • y k) ∈ integralForms ι

end R3B051B052FollowupExpected
