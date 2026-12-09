import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance

/-!
Independent literal statement definitions for the R2 selected-row diagonal
price. These fixtures import only baseline type/support modules, never the
new SelectedDiagonalPrice proof module. They were authored after the baseline.
The pre-body literal consumer was frozen separately; this additive fixture
must retain its own actual commit/provenance.

No statement below asserts strict-cap affordability.
-/
noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R2S34PlusExpected

def PrimePriceNonneg : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D) (p : ℕ),
    0 ≤ (w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p

def LevelPriceNonneg : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D),
    0 ≤ (w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) *
      (D.allowedLoss D.N * log D.N)

def PrimePriceLeTotal : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D) {p : ℕ},
    p ∈ (m48ExceptionalPlaces D).erase D.N →
    (w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p ≤
      (w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) *
        (D.allowedLoss D.N * log D.N) +
      ∑ q ∈ (m48ExceptionalPlaces D).erase D.N,
        (w.n : ℝ) * (D.m48ProjectedClearance q : ℝ) * log q

def DeterminantNorm : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (A : Matrix (Fin w.n) (Fin w.n) embValRing),
    A.det = (p : embValRing) ^ (D.m48ProjectedClearance p * w.n) →
    ‖ιₚ A.det‖ = exp (-((w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p))

def DiagonalLocal : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [Fact p.Prime], p ∈ D.nonsplitPrimes →
    ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
    ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
      A.det = (p : embValRing) ^ (D.m48ProjectedClearance p * w.n) ∧
      exp (-((w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p)) ≤ ‖ιₚ A.det‖ ∧
      ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι

def DiagonalIndex : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D),
    D.IndexLe w.y
      ((w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) *
          (D.allowedLoss D.N * log D.N) +
        ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
          (w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p)

/-- A missing log p is a different determinant-price claim. -/
def WrongDiagonalMissingLog : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [Fact p.Prime], p ∈ D.nonsplitPrimes →
    ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
    ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
      A.det = (p : embValRing) ^ (D.m48ProjectedClearance p * w.n) ∧
      exp (-((w.n : ℝ) * (D.m48ProjectedClearance p : ℝ))) ≤ ‖ιₚ A.det‖ ∧
      ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι

/-- Charging the level twice must not compare as the exact literal price. -/
def WrongDiagonalDoubleLevel : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D),
    D.IndexLe w.y
      (2 * ((w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) *
          (D.allowedLoss D.N * log D.N)) +
        ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
          (w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p)

/-- Restricting the twist test to the identity loses the full local interface. -/
def WrongDiagonalIdentityTwist : Prop :=
  ∀ {P : Parameters} (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [Fact p.Prime], p ∈ D.nonsplitPrimes →
    ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), ϑ = 1 →
      p.Coprime ϑ.levelNorm →
    ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
      A.det = (p : embValRing) ^ (D.m48ProjectedClearance p * w.n) ∧
      exp (-((w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p)) ≤ ‖ιₚ A.det‖ ∧
      ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι

end R2S34PlusExpected
