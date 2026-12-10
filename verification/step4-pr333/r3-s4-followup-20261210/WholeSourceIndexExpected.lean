import Zeta23Arithmetic.Research.Step4Compression.S4.UniversalSourceDepth

/-!
Literal expectations for the actual whole integral source and the original
arbitrary-family index contract. Frozen before the new candidate bodies.
No new marked cost or whole-source candidate is imported here.
The rational scale is fixed before callers, places and twists. The real
charge has no place, mark or twist dependence. Retained actual arithmetic
inputs carry Alpoge / Claude / Anthropic attribution and their own separate
qualification obligations. No admission or independence is asserted.
-/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace R3S4FollowupWholeSourceIndexExpected

def wholeSourceIndex : Prop :=
  ∀ {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p),
    let M : Submodule embValRing D.ramifiedColumns :=
      Data.integralColumns.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let N : Submodule embValRing D.rows :=
      ⨅ (ϑ : D.MFoldTwist) (_ : p.Coprime ϑ.levelNorm),
        (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    ∃ r : ℕ,
      (r : ℝ) ≤ ((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ)) *
        (finrank ℂ D.Column : ℝ) ∧
      IndexDvd M (N.comap
        (((q : ℂ) • D.projectedPoincare 1).restrictScalars embValRing))
        ((p : embValRing)^r)

def arbitraryFamilyIndex : Prop :=
  ∀ {P : Parameters} (D : Data P) {q : ℚ}
    (v : ∀ l [Fact l.Prime],
      ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2
      (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified),
    D.IndexLe y
      ((128 / (3 * D.logB) + 1441 / (3 * D.logB^2)) *
        t.card * finrank ℂ D.Column * D.budget)

end R3S4FollowupWholeSourceIndexExpected
