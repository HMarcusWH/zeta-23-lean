import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33TriangleOrderedDefs

/-! Exact statements of the archived first-arrow and ordered triangle receipts.
The fixed recursive product and retained triangle are prior definitions. -/
noncomputable section
open ComplexInnerProductSpace Finset Module ComplexConjugate
open scoped InnerProductSpace
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M33OrderedTriangle

def FirstGram : Prop :=
  ∀ {I V : Type} {F : ℕ → ℕ → Type} [∀ i n, NormedAddCommGroup (F i n)]
    [∀ i n, InnerProductSpace ℂ (F i n)] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {m : ℕ} {w : I → ℕ → ℕ} {M : ℕ → (I → ℂ) → Prop}
    {a : I → ∀ i n, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    {j : ∀ i, V →ₗᵢ[ℂ] F i 0} {G : Prop} (h : IsTriangle m w M a d j G)
    [∀ t n, NeZero (w t n)] (i : ℕ) (hi : i < m) (t : I),
    ∃ S : End ℂ V, ∀ x y : V,
      (w t 0 : ℂ) * ⟪a t i 0 (j i x), a t i 0 (j i y)⟫_ℂ = ⟪x, S y⟫_ℂ

def OrderedChain : Prop :=
  ∀ {I V : Type} {F : ℕ → ℕ → Type} [∀ i n, NormedAddCommGroup (F i n)]
    [∀ i n, InnerProductSpace ℂ (F i n)] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {m : ℕ} {w : I → ℕ → ℕ} {M : ℕ → (I → ℂ) → Prop}
    {a : I → ∀ i n, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    {j : ∀ i, V →ₗᵢ[ℂ] F i 0} {G : Prop} (h : IsTriangle m w M a d j G)
    [∀ t n, NeZero (w t n)] (hG : G) {U : Type} [AddCommGroup U] [Module ℂ U]
    {s : U → V} (S : I → ℕ → End ℂ U),
    (∀ i < m, ∀ t x y,
      (w t 0 : ℂ) * ⟪a t i 0 (j i x), a t i 0 (j i (s y))⟫_ℂ = ⟪x, s (S t i y)⟫_ℂ) →
    ∀ n i, i + n = m → ∃ κ, M (n * n) κ ∧ ∀ t x y,
      ⟪weightedChain w a t i n (j i x), weightedChain w a t i n (j i (s y))⟫_ℂ =
        κ t * (w t 0 * (w t 1 : ℂ) ^ n / w t n) *
          ⟪x, s (m33OrderedGram (S t) n i y)⟫_ℂ

def FirstGramFamily : Prop :=
  ∀ {I V : Type} {F : ℕ → ℕ → Type} [∀ i n, NormedAddCommGroup (F i n)]
    [∀ i n, InnerProductSpace ℂ (F i n)] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {m : ℕ} {w : I → ℕ → ℕ} {M : ℕ → (I → ℂ) → Prop}
    {a : I → ∀ i n, F i n →ₗ[ℂ] F i (n + 1)}
    {d : I → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    {j : ∀ i, V →ₗᵢ[ℂ] F i 0} {G : Prop} (h : IsTriangle m w M a d j G)
    [∀ t n, NeZero (w t n)],
    ∃ S : I → ℕ → End ℂ V, ∀ i < m, ∀ t x y,
      (w t 0 : ℂ) * ⟪a t i 0 (j i x), a t i 0 (j i y)⟫_ℂ = ⟪x, S t i y⟫_ℂ

end Step4PR333Expected.M33OrderedTriangle
