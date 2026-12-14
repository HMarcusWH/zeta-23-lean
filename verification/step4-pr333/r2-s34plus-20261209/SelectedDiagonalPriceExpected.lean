import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedDiagonalPrice

/-! Literal expected types frozen before the candidate proof body.
Baseline: 89c509ce4257c4ba5e19cd2c7c1ee93f423ca7c4.
These are actual selected-row price claims, not strict-cap affordability.
-/

noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34Plus

example {P : Parameters} (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [Fact p.Prime] (hp : p ∈ D.nonsplitPrimes)
    (ι : PadicPlace p) (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) :
    ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
      A.det = (p : embValRing) ^ (D.m48ProjectedClearance p * w.n) ∧
      exp (-((w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p)) ≤ ‖ιₚ A.det‖ ∧
      ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι :=
  selected_diagonal_local_matrix D w hp ι ϑ hQ

example {P : Parameters} (D : Data P) (w : M48SelectedPrefix D) :
    D.IndexLe w.y
      ((w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) *
          (D.allowedLoss D.N * log D.N) +
        ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
          (w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p) :=
  selected_diagonal_index D w

#print axioms selected_diagonal_local_matrix
#print axioms selected_diagonal_index
