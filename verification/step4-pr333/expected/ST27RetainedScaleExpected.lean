import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Expected propositions for the scalar consequences of ST27 equations (6)
and (8), written separately from the candidate and without proof imports. -/

open Filter

namespace ST27RetainedScaleExpected

def ChangeOfScale : Prop :=
  ∀ (R : ℝ → ℝ) (δ k C : ℝ) (N : ℕ),
    0 < δ → k ≤ δ * N → 0 ≤ C →
    (∀ᶠ u : ℝ in atTop, |R (Real.exp u)| ≤ C / u ^ N) →
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, x ^ δ ≤ u →
      |R (Real.exp u)| ≤ C * x ^ (-k)

def SecondScale : Prop :=
  ∀ (R S : ℝ → ℝ) (δ b K : ℝ), 0 < δ → 0 ≤ b →
    (∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ u : ℝ in atTop, |R (Real.exp u)| ≤ C / u ^ N) →
    (∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ u : ℝ in atTop, |S (Real.exp u)| ≤ C / u ^ N) →
    ∀ᶠ x : ℝ in atTop, ∀ (u A : ℝ), x ^ δ ≤ u → |A| ≤ x ^ b →
      |R (Real.exp u) - A * S (Real.exp u)| ≤ x ^ (-K)

def OriginalScale : Prop :=
  ∀ (R S : ℝ → ℝ) (δ b p q C : ℝ), 0 < δ → 0 ≤ b → p < q → 0 ≤ C →
    (∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ u : ℝ in atTop, |R (Real.exp u)| ≤ M / u ^ N) →
    (∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ u : ℝ in atTop, |S (Real.exp u)| ≤ M / u ^ N) →
    (∀ᶠ x : ℝ in atTop, ∃ u A : ℝ, x ^ δ ≤ u ∧ |A| ≤ x ^ b ∧
      R x - R (Real.exp u) + A * S (Real.exp u) ≤ C * x ^ p) →
    ∀ᶠ x : ℝ in atTop, R x ≤ x ^ q

end ST27RetainedScaleExpected
