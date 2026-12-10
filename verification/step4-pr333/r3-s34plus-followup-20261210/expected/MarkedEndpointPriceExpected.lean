import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48MarkedIntermediate

/-!
Literal expectations for the R3-03 follow-up.  These statements were written
before the new endpoint-cost proof bodies.  The imported R3-02 theorem retains
the B051/B052 arithmetic attribution and is not independently qualified.

The first statement bounds the original repeated marked-fiber sum itself.
The second exposes its actual determinant divisor and one fixed real price,
uniform in every allowed twist.  That real price contains no place or mark.
No original endpoint index theorem is an input to either expectation.
-/

noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace R3S34PlusFollowupExpected

def marked_endpoint_raw_cost_expected : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]
    (ι : PadicPlace p) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ),
    ((List.replicate D.m Λ.attach.toList).flatten.map fun u =>
      (128 * D.markExponent u.1 * (D.logB / (D.m * p)) +
        1 / D.x ^ 14 * D.jetCeil p + D.x ^ 40) * finrank ℂ D.Column).sum ≤
      (129 / D.logB) * D.loss p * finrank ℂ D.Column

def marked_endpoint_local_matrix_expected : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]
    (ι : PadicPlace p) (hp : p ∈ D.nonsplitPrimes)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2
      (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified),
    ∃ l : ℕ,
      (l : ℝ) ≤ (129 / D.logB) * D.loss p * finrank ℂ D.Column ∧
      ∃ B : Matrix (Fin n) (Fin n) embValRing,
        B.det ∣ (p : embValRing)^(l * t.card) ∧
        exp (-((129 / D.logB) * D.loss p * finrank ℂ D.Column *
          (t.card : ℝ) * log (p : ℝ))) ≤ ‖ιₚ B.det‖ ∧
        ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm → ∀ i,
          D.Θ ϑ (∑ k, B i k • y k) ∈ integralForms ι

end R3S34PlusFollowupExpected
