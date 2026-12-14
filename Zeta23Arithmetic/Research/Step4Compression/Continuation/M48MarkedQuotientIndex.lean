import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer

/-!
R3-02 follow-up: the actual full marked quotient has the retained determinant
price, without replacing that price by a uniform row-clearance exponent.

The retained product-type theorem gives one exponent bounded by
`3 * loss p * finrank ℂ D.Column`. At a nonsplit prime this is exactly
`allowedLoss p * finrank ℂ D.Column`, whose logarithmic sum is already bounded
by the retained global budget theorem. Pullback through the literal ramified
inclusion and the actual marked physical-integrality bridge preserve that
exponent. The finite-translate sum costs its product with the translate count.

The physical target intersects all permitted multifold twists, so the matrix
for each finite family can be chosen before the twist. The exponent and matrix
may depend on the local place; their displayed bound does not. No ramified
retraction, discrete valuation, invariant-factor profile, row independence, or
estimate of the actual extra physical kernel is assumed.

Retained B051/B052, marked gauges, seesaw and projected-integrality attribution:
Alpöge / Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
This is a retained-input certificate, not an independent arithmetic supplier.
-/

noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace Data
variable {P : Parameters} (D : Data P)

/-- The actual locally integral ramified source, after any finite set of
projected translates, has a physical quotient index at most the retained
marked type charge. Its target is simultaneous in all permitted twists. -/
theorem m48_marked_physical_quotient_index {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p) :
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
          ((p : embValRing)^(l * t.card)) := by
  intro M N f
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨l, hl, hidx⟩ := hΛ.1.hasType_prod_markOperator_pow.2
  refine ⟨l, by simpa only [Data.allowedLoss, if_pos hp] using hl, ?_⟩
  have hcomap (s : D.G) : IndexDvd M (N.comap (f s)) ((p : embValRing)^l) := by
    refine hidx.comap (D.ramifiedColumns.subtype.restrictScalars embValRing) le_rfl ?_
    intro φ _ hφ
    change f s φ ∈ N
    simp only [N, Submodule.mem_iInf, Submodule.mem_comap]
    intro ϑ hQ
    exact D.m48_marked_physical_integral ι hp hΛ vq ϑ hQ s hφ
  intro t
  simpa only [← pow_mul] using IndexDvd.sup (f := f) (N' := N) hcomap t

/-- The full marked type produces an actual coefficient matrix on every
eligible finite family. Its determinant charge is independent of the place
and twist after bounding the local natural exponent by
`allowedLoss p * finrank ℂ D.Column`.
The same matrix clears all permitted twists at the chosen place. -/
theorem m48_marked_physical_family_matrix {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p) :
    ∃ l : ℕ, (l : ℝ) ≤ D.allowedLoss p * finrank ℂ D.Column ∧
      ∀ (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows),
        (∀ i, y i ∈ Set.image2 (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
          (↑t : Set D.G) D.integralRamified) →
        ∃ B : Matrix (Fin n) (Fin n) embValRing,
          B.det ∣ (p : embValRing)^(l * t.card) ∧
          ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm → ∀ i,
            D.Θ ϑ (∑ k, B i k • y k) ∈ integralForms ι := by
  let M : Submodule embValRing D.ramifiedColumns :=
    Data.integralColumns.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
  let N : Submodule embValRing D.rows :=
    ⨅ (ϑ : D.MFoldTwist), ⨅ (_ : p.Coprime ϑ.levelNorm),
      (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
  let f (s : D.G) : D.ramifiedColumns →ₗ[embValRing] D.rows :=
    (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)
  obtain ⟨l, hl, hindex⟩ := D.m48_marked_physical_quotient_index ι hp hΛ vq
  refine ⟨l, hl, ?_⟩
  intro t n y hy
  have hspan (i : Fin n) :
      y i ∈ span embValRing (Set.image2 (f ·) (↑t : Set D.G)
        (↑M : Set D.ramifiedColumns) ∪ (↑N : Set D.rows)) := by
    obtain ⟨s, hs, φ, hφ, he⟩ := hy i
    apply Submodule.subset_span
    left
    refine ⟨s, hs, φ, ?_, he⟩
    change (φ : D.Column) ∈ Data.integralColumns
    exact hφ p
  obtain ⟨B, hdet, hrows⟩ := hindex t n y hspan
  refine ⟨B, hdet, ?_⟩
  intro ϑ hQ i
  have hi := hrows i
  change (∑ k, B i k • y k) ∈ N at hi
  exact (Submodule.mem_iInf.mp (Submodule.mem_iInf.mp hi ϑ)) hQ

end Data
