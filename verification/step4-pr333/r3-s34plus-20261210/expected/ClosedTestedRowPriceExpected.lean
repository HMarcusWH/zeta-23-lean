import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedDiagonalPrice

/-! Closed literal propositions for the inherited comparator.
These mechanically retain the pre-body binder lists and conclusions.
Packaging occurred after candidate authoring; the earlier parameterized
fixtures and their pre-body commits remain unchanged. No candidate import. -/
noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

namespace R3S34PlusClosedExpected

def selected_uniform_row_depth_expected : Prop :=
  ∀ {P : Parameters}
    (D : Data P) (w : M48SelectedPrefix D) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ D.nonsplitPrimes) (i : Fin w.n),
    ∃ e : ℕ, e ≤ D.m48ProjectedClearance p ∧
    (∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
      D.Θ ϑ ((p : embValRing)^e • w.y i) ∈ integralForms ι) ∧
    (∀ j < e, ¬ (∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist),
      p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^j • w.y i) ∈ integralForms ι))

def selected_tested_row_local_matrix_expected : Prop :=
  ∀ {P : Parameters}
    (D : Data P) (w : M48SelectedPrefix D) {p : ℕ} [Fact p.Prime]
    (ι : PadicPlace p) (ϑ : D.MFoldTwist) (e : Fin w.n → ℕ)
    (htest : ∀ i, D.Θ ϑ ((p : embValRing)^(e i) • w.y i) ∈ integralForms ι),
    ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
    A.det = (p : embValRing)^(∑ i, e i) ∧
    exp (-((∑ i, e i : ℕ) : ℝ) * log (p : ℝ)) ≤ ‖ιₚ A.det‖ ∧
    ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι

def selected_tested_row_index_expected : Prop :=
  ∀ {P : Parameters}
    (D : Data P) (w : M48SelectedPrefix D) (e : ℕ → Fin w.n → ℕ)
    (htest : ∀ p [Fact p.Prime], p ∈ (m48ExceptionalPlaces D).erase D.N →
      ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ i, D.Θ ϑ ((p : embValRing)^(e p i) • w.y i) ∈ integralForms ι),
    D.IndexLe w.y ((w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) *
      (D.allowedLoss D.N * log D.N) +
    ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
      ((∑ i, e p i : ℕ) : ℝ) * log (p : ℝ))

def selected_tested_row_exact_short_expected : Prop :=
  ∀ {P : Parameters}
    (D : Data P) (w : M48SelectedPrefix D) (e : ℕ → Fin w.n → ℕ)
    (htest : ∀ p [Fact p.Prime], p ∈ (m48ExceptionalPlaces D).erase D.N →
      ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ i, D.Θ ϑ ((p : embValRing)^(e p i) • w.y i) ∈ integralForms ι)
    (hcap : (w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) *
        (D.allowedLoss D.N * log D.N) +
      ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
        ((∑ i, e p i : ℕ) : ℝ) * log (p : ℝ) ≤
      5 * D.rowDim * log (1+D.b^2) * D.budget),
    ExactShort D

end R3S34PlusClosedExpected
