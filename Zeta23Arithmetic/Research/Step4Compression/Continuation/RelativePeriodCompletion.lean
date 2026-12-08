import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The span needed to complete a given M48 prefix lives in the row space.
The local integrality and conjugate norm tests below are the M49 generator
tests, with the same period function at every place. The span can use the
rows already selected. The remaining arithmetic problem is to exhibit an
actual short prefix and prove this relative coverage for it. -/
noncomputable section
open Real Matrix Module LinearMap Submodule Parameters Data Space LevelPlaces.LevelForm
open scoped BigOperators Matrix
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {P : Parameters}

/-- Actual principal forms satisfying the local and Archimedean tests that
an appended generator in the M49 receipt must pass. -/
def admissiblePeriodGenerators (D : Data P) (c : D.MFoldTwist → ℂˣ) :
    Set (D.principalForms (D.spaceY 0)) :=
  {φ | (∀ ϑ l [Fact l.Prime] ι, l.Coprime ϑ.levelNorm →
          (c ϑ / c 1 : ℂ) • D.iotaAtLevel ϑ φ ∈ integralForms (l := l) ι) ∧
       ∀ (σ : ℂ ≃+* ℂ) g,
          weylNormSq (σ ∘ (D.ι .one φ).1 g) ≤ exp (D.x₁ ^ 2 * D.b ^ 2)}

/-- The projected admissible generators need only cover directions missing
from this particular prefix. One period is chosen before any local test. -/
def relativePeriodCoverage (D : Data P) {n : ℕ} (y : Fin n → D.rows) : Prop :=
  ∃ c : D.MFoldTwist → ℂˣ, D.CostsSquares (2 * D.m * D.m) (c ·) ∧
    span ℂ (Set.range y ∪ D.goodProjTranslate 1 '' admissiblePeriodGenerators D c) = ⊤

/-- An extension selected from the union cannot reuse a prefix row. Thus
every new row has an admissible preimage for precisely the period supplied. -/
theorem fixedCompletion_of_relative_span (D : Data P) {n : ℕ} (y : Fin n → D.rows)
    (V δ : ℝ) (hi : LinearIndependent ℂ y) (hI : D.IndexLe y δ)
    (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)
    (c : D.MFoldTwist → ℂˣ) (hc : D.CostsSquares (2 * D.m * D.m) (c ·))
    (hspan : span ℂ (Set.range y ∪
        D.goodProjTranslate 1 '' admissiblePeriodGenerators D c) = ⊤) :
    ∃ w : M49FixedCompletion D n y V δ, w.period = c := by
  classical
  obtain ⟨k, z, hz, hind, hdim⟩ := exists_extend_basis_of_span_eq_top hi hspan
  have hgen (a : Fin k) :
      z a ∈ D.goodProjTranslate 1 '' admissiblePeriodGenerators D c := by
    rcases hz a with ⟨i, he⟩ | h
    · have bad : (Sum.inl i : Fin n ⊕ Fin k) = Sum.inr a := hind.injective he
      cases bad
    · exact h
  choose ψ hψ hproj using hgen
  obtain ⟨θ, hfit⟩ := exists_isFitFamily D
  obtain ⟨e, he, hindex⟩ := hI
  exact ⟨{
    k := k
    z := z
    period := c
    period_cost := hc
    generator := ψ
    generator_eq := hproj
    generator_integral := fun a => (hψ a).1
    generator_norm := fun a => (hψ a).2
    θ := θ
    fit := hfit
    e := e
    sum_e := he
    prefix_index := hindex
    independent := hind
    dim_eq := hdim
    prefix_cov := hy }, rfl⟩

/-- Every fixed completion recovers relative coverage on its own rows and
with its own period, including when its complement has dimension zero. -/
theorem relative_span_of_fixedCompletion (D : Data P) {n : ℕ} (y : Fin n → D.rows)
    {V δ : ℝ} (w : M49FixedCompletion D n y V δ) :
    span ℂ (Set.range y ∪
      D.goodProjTranslate 1 '' admissiblePeriodGenerators D w.period) = ⊤ := by
  classical
  have hcard : Fintype.card (Fin n ⊕ Fin w.k) = finrank ℂ D.rows := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using w.dim_eq.symm
  have hfull := w.independent.span_eq_top_of_card_eq_finrank' hcard
  apply top_unique
  rw [← hfull]
  apply span_mono
  rintro _ ⟨i, rfl⟩
  cases i with
  | inl a => exact Or.inl ⟨a, rfl⟩
  | inr a =>
    exact Or.inr ⟨w.generator a, ⟨w.generator_integral a, w.generator_norm a⟩,
      w.generator_eq a⟩

/-- Exact reduction of the universal supply in M50. Each direction uses
the same selected prefix. Its local index allowance and its conjugate
covolume allowance are the actual values fixed by that prefix. -/
theorem taggedSupply_iff_relative_coverage :
    M50TaggedSupply ↔ ∀ (P : Parameters) (D : Data P),
      ∃ p : M48StrongPrefix D, relativePeriodCoverage D p.w.basis.y := by
  constructor
  · intro supply P D
    obtain ⟨r⟩ := supply P D
    exact ⟨r.prefix, r.completion.period, r.completion.period_cost,
      relative_span_of_fixedCompletion D r.prefix.w.basis.y r.completion⟩
  · intro supply P D
    obtain ⟨p, c, hc, hspan⟩ := supply P D
    obtain ⟨w, _⟩ := fixedCompletion_of_relative_span D p.w.basis.y
      (m49PrefixV D p) (m49PrefixDelta D p) p.w.basis.row_independent
      p.w.index p.w.covolume c hc hspan
    exact ⟨⟨p, w⟩⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
