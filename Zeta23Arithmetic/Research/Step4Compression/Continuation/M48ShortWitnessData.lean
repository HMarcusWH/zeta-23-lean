import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48TaggedBasisData
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! M48: the actual scale, generators, tags, selected span, index and
covolume are retained in a single witness. The normalization is an
explicit premise here. Source arithmetic credited to Alpöge / Claude /
Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. All candidate bodies are uncompiled. -/
noncomputable section
open Finset Module LinearMap Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

variable {P : Parameters}

abbrev m48ScaledMap (D : Data P) (q : ℚ) : D.G → D.ramifiedColumns →ₗ[ℂ] D.rows :=
  (q : ℂ) • D.projectedPoincare

/-- Exactly the retained short-form input, with the scale and generator
set fixed before t, n, y, σ, primes, and twists are quantified. -/
structure M48Normalization (D : Data P) where
  q : ℚ
  q_pos : 0 < q
  S : Set D.ramifiedColumns
  integral : S ⊆ D.integralRamified
  spanning : span ℂ S = ⊤
  norm_bound : ∀ φ ∈ S, ∀ s (σ : ℂ ≃+* ℂ),
    (D.Θ 1 (m48ScaledMap D q s φ)).normSqAt σ ≤
      exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget)
  index_bound : ∀ (t : Finset D.G) n (y : Fin n → D.rows),
    (∀ i, y i ∈ Set.image2 (fun s φ => m48ScaledMap D q s φ) (t : Set D.G) D.integralRamified) →
      D.IndexLe y (t.card*finrank ℂ D.Column*D.budget)

/-- Ramified columns use the additive group induced by their complex module.
Keep it available when dependent tagged-basis fields are projected. -/
instance (priority := high) m48RamifiedColumnsAddCommGroup (D : Data P) :
    AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ

/-- A single actual witness. The smaller index price is not inferred by
lowering a previously proved IndexLe bound; it is proved using index_bound
on the exact same family with the used translate set. -/
structure M48ShortWitness (D : Data P) (t : Finset D.G) where
  normalization : M48Normalization D
  basis :
    letI : AddCommGroup D.ramifiedColumns := m48RamifiedColumnsAddCommGroup D
    M48TaggedBasis (m48ScaledMap D normalization.q) normalization.S t
  original_span : span ℂ (Set.range basis.y) = ⨆ s ∈ t, (D.projectedPoincare s).range
  used_span : span ℂ (Set.range basis.y) = ⨆ s ∈ basis.used, (D.projectedPoincare s).range
  original_dim : basis.n = finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)
  used_dim : basis.n = finrank ℂ ↥(⨆ s ∈ basis.used, (D.projectedPoincare s).range)
  member_integral_image : ∀ i, basis.y i ∈ Set.image2
    (fun s φ => m48ScaledMap D normalization.q s φ) (basis.used : Set D.G) D.integralRamified
  index : D.IndexLe basis.y (basis.used.card*finrank ℂ D.Column*D.budget)
  norm_all : ∀ i (σ : ℂ ≃+* ℂ), (D.Θ 1 (basis.y i)).normSqAt σ ≤
    exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget)
  covolume : ∀ σ, covolumeSq (D.Θ 1 ∘ basis.y) σ ≤
    exp (basis.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget))

end Zeta23Arithmetic.Research.Step4Compression.Continuation
