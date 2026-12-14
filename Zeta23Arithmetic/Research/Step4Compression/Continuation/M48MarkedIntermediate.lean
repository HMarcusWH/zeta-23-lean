import Zeta23.Step4Compression.Common.TruncatedImageFiltration
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer

/-!
R3-02: arithmetic comparison at every intermediate marked truncation.

Write A for the local integral columns, Y for the product of marked Hecke
operators to the m-th power, and j for `jetCeil p`.  If a ≤ j, then
`p^(j-a) (Y(A)+p^a A) ⊆ Y(A)+p^j A`.  Applying the literal ramified inclusion
and actual scaled projected map therefore gives a physical residual depth
`j-a`.  This is a torsion-depth comparison, not an assertion that ramified
intersection commutes with the image filtration.

The B051/B052 type theorem at the same a supplies a determinant charge before
any caller family or multifold twist is chosen.  The family matrix below is
chosen before all allowed multifold twists by using their intersection target.
The displayed bound keeps the full column dimension and translate factor.

Retained arithmetic attribution: Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
This module does not supply the affordable selected or universal cap.
-/

noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace Data
variable {P : Parameters} (D : Data P)

/-- The actual physical image of the intermediate marked source lattice has
residual depth at most `jetCeil p - a`, uniformly in every permitted twist. -/
theorem m48_marked_intermediate_physical {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (a : ℕ) (ha : a ≤ D.jetCeil p) (s : D.G) {φ : D.ramifiedColumns}
    (hφ : (φ : D.Column) ∈ Data.integralColumns.map
        ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
      (p : embValRing)^a • Data.integralColumns) :
    ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
      D.Θ ϑ ((p : embValRing)^(D.jetCeil p - a) •
        (((q : ℂ) • D.projectedPoincare s) φ)) ∈ integralForms ι := by
  intro ϑ hQ
  have hmul := Zeta23.Step4Compression.Common.pow_sub_smul_mem_truncated_image
    (Data.integralColumns (D := D))
    (Data.integralColumns.map ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m))
    (p : embValRing) ha (φ : D.Column) hφ
  have h := D.m48_marked_physical_integral ι hp hΛ vq ϑ hQ s
    (φ := (p : embValRing)^(D.jetCeil p - a) • φ) hmul
  let f := (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)
  change D.Θ ϑ (f ((p : embValRing)^(D.jetCeil p - a) • φ)) ∈ integralForms ι at h
  change D.Θ ϑ ((p : embValRing)^(D.jetCeil p - a) • f φ) ∈ integralForms ι
  simpa only [map_smul] using h

/-- A source-derived intermediate determinant charge for every actual finite
family. The coefficient matrix works for all coprime multifold twists at once.
The displayed bound is uniform in caller families and twists at a fixed place
and full mark. An all-place charge needs a separate majorant of the marked
fiber sums. No independence of the input rows is assumed. -/
theorem m48_marked_intermediate_family_matrix {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (a : ℕ) (ha : a ≤ D.jetCeil p) :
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
              (∑ k, B i k • y k)) ∈ integralForms ι := by
  have htype := HasType.prod
    (List.replicate D.m Λ.attach.toList).flatten
    (fun u _ => hΛ.1.hasType_markOperator a u.2)
  have hop : (((List.replicate D.m Λ.attach.toList).flatten.map
      hΛ.1.markOperator).prod) =
      (Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m := by
    simp
  rw [hop] at htype
  obtain ⟨l, hl, hidx⟩ := htype.2
  refine ⟨l, hl, ?_⟩
  intro t n y hy
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  let f (s : D.G) : D.ramifiedColumns →ₗ[embValRing] D.rows :=
    (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)
  let M : Submodule embValRing D.ramifiedColumns :=
    Data.integralColumns.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
  let N : Submodule embValRing D.rows :=
    ⨅ (ϑ : D.MFoldTwist), ⨅ (_ : p.Coprime ϑ.levelNorm),
      (integralForms ι).comap (((D.Θ ϑ).restrictScalars embValRing).comp
        ((p : embValRing)^(D.jetCeil p - a) • LinearMap.id))
  have hcomap (s : D.G) : IndexDvd M (N.comap (f s)) ((p : embValRing)^l) := by
    refine hidx.comap (D.ramifiedColumns.subtype.restrictScalars embValRing) le_rfl ?_
    intro φ _ hφ
    change f s φ ∈ N
    simp only [N, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    intro ϑ hQ
    exact D.m48_marked_intermediate_physical ι hp hΛ vq a ha s hφ ϑ hQ
  have hspan (i : Fin n) :
      y i ∈ span embValRing (Set.image2 (f ·) (↑t : Set D.G)
        (↑M : Set D.ramifiedColumns) ∪ (↑N : Set D.rows)) := by
    obtain ⟨s, hs, φ, hφ, he⟩ := hy i
    apply Submodule.subset_span
    left
    refine ⟨s, hs, φ, ?_, he⟩
    change (φ : D.Column) ∈ Data.integralColumns
    exact hφ p
  obtain ⟨B, hdet, hrows⟩ := IndexDvd.sup (f := f) (N' := N) hcomap t n y hspan
  refine ⟨B, by simpa only [← pow_mul] using hdet, ?_⟩
  intro ϑ hQ i
  have hi := hrows i
  change (∑ k, B i k • y k) ∈ N at hi
  have hi' := (Submodule.mem_iInf.mp (Submodule.mem_iInf.mp hi ϑ)) hQ
  exact hi'

end Data
