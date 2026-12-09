import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedReceiptData

/-! Supplemental literal comparison for original frozen S34.08.

This describes the identities exposed by a source join on one supplied tag.
It is authored during central integration, using the independent same-witness
compatibility specification. It is not a historical registry fixture and does
not define the absent advertised `joint_short_completion_receipt_target`.
The original nominal receipt and the newer literal compatibility theorem are
compared separately. Neither conditional statement constructs the input tag.
-/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333IntegrationExpected.S34SourceJoin

/-- The selected short rows, completion, period, fit and all local losses are
one tag's stored witnesses throughout both embeddings. -/
def LiteralWitness {P : Parameters} (D : Data P) (r : M49TaggedReceipt D) : Prop :=
    let s := r.prefix
    let c := r.completion
    let periodRatio : PrimePadicIso → ℂ := fun ι => (c.period (c.θ ι)/c.period 1 : ℂ)
    0 < s.w.normalization.q ∧
    (∀ a, s.w.basis.y a =
      ((s.w.normalization.q : ℂ) • D.projectedPoincare)
        (s.w.basis.tag a).1 (s.w.basis.a (s.w.basis.tag a).2)) ∧
    (∀ a, s.w.basis.y a ∈ Set.image2
      (fun t v => ((s.w.normalization.q : ℂ) • D.projectedPoincare) t v)
      (s.w.basis.used : Set D.G) D.integralRamified) ∧
    0 < s.w.basis.n ∧
    Function.Injective (D.Θ 1) ∧
    LinearIndependent ℂ (s.w.basis.y ⊕ᵥ c.z) ∧
    D.rowDim = s.w.basis.n+c.k ∧
    D.IsFitFamily c.θ ∧
    D.IndexLe s.w.basis.y (m49PrefixDelta D s) ∧
    D.CostsSquares (2*D.m*D.m) (c.period ·) ∧
    D.𝔷 (1:D.MFoldTwist) ≠ 0 ∧
    (∀ place, D.𝔷 (c.θ place) ≠ 0) ∧
    HeightLe (2*D.rowDim*(2*(D.logB*D.budget)-D.mainHeight))
      (fun place => D.𝔷 (1:D.MFoldTwist)^2 / D.𝔷 (c.θ place)^2) ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ s.w.basis.y) σ ≤ exp (m49PrefixV D s)) ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ (s.w.basis.y ⊕ᵥ c.z)) σ ≤
      exp (m49PrefixV D s + m49Q D c.k)) ∧
    (∀ σ,
      let gram := pairingMatrix (D.Θ 1 ∘ (s.w.basis.y ⊕ᵥ c.z)) (fun _ => σ)
      let prefixGram := gram.toBlocks₁₁
      let mixedGram := gram.toBlocks₁₂
      let complementGram := gram.toBlocks₂₂
      prefixGram.det ≠ 0 →
        ‖(complementGram-mixedGramᴴ*prefixGram⁻¹*mixedGram).det‖ ≤ exp (m49Q D c.k)) ∧
    (∀ place, periodRatio place ≠ 0) ∧
    HeightLe (m49G D) (fun place => (‖periodRatio place‖^2:)⁻¹) ∧
    (∀ primes : Finset ℕ, ∑ prime ∈ primes, c.e prime ≤ m49PrefixDelta D s) ∧
    (∀ place j,
      ∀ left ∈ m49Lattice D c.θ place (j.comp (starRingEnd ℂ)),
      ∀ right ∈ m49Lattice D c.θ place j, ‖j ⟪left,right⟫_ℂ‖ ≤ 1) ∧
    (∀ (place : PrimePadicIso) (j : ℂ →+* ℂ_[place.1]),
      ∃ A : Matrix (Fin s.w.basis.n ⊕ Fin c.k) (Fin s.w.basis.n ⊕ Fin c.k) ℂ,
        exp (-c.e place.1) * ‖j (periodRatio place)‖^c.k ≤ ‖j A.det‖ ∧
        ∀ a, ∑ b, A a b • D.Θ (c.θ place) ((s.w.basis.y ⊕ᵥ c.z) b) ∈
          m49Lattice D c.θ place j) ∧
    (∀ (place : PrimePadicIso) (j : ℂ →+* ℂ_[place.1]),
      let conjugateEmbedding := j.comp (starRingEnd ℂ)
      ∃ A B : Matrix (Fin s.w.basis.n ⊕ Fin c.k) (Fin s.w.basis.n ⊕ Fin c.k) ℂ,
        (∀ a, ∑ b, A a b • D.Θ (c.θ place) ((s.w.basis.y ⊕ᵥ c.z) b) ∈
          m49Lattice D c.θ place conjugateEmbedding) ∧
        (∀ a, ∑ b, B a b • D.Θ (c.θ place) ((s.w.basis.y ⊕ᵥ c.z) b) ∈
          m49Lattice D c.θ place j) ∧
        exp (-2*c.e place.1) * ‖conjugateEmbedding (periodRatio place)‖^c.k *
          ‖j (periodRatio place)‖^c.k ≤ ‖conjugateEmbedding A.det‖ * ‖j B.det‖) ∧
    HeightLe (m49PrefixV D s + 2*m49PrefixDelta D s + m49Q D c.k + (c.k:ℝ)*m49G D)
      (fun place => D.𝔷 (c.θ place)/D.𝔷 1) ∧
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget)) ≤
      m49PrefixV D s + 2*m49PrefixDelta D s + m49Q D c.k + (c.k:ℝ)*m49G D ∧
    m49Q D c.k + (c.k:ℝ)*m49G D ≤ (c.k:ℝ)*(D.b^3/8)


/-- Original source root's implicit parameter binder is retained. -/
def Conditional : Prop :=
  ∀ {P : Parameters} (D : Data P) (r : M49TaggedReceipt D), LiteralWitness D r

/-- The separately checked new compatibility API takes P explicitly. -/
def ExplicitConditional : Prop :=
  ∀ (P : Parameters) (D : Data P) (r : M49TaggedReceipt D), LiteralWitness D r

/-- Existence is a separate proposition, never inferred from a supplied tag. -/
def WithoutSuppliedTag : Prop :=
  ∀ (P : Parameters) (D : Data P), ∃ r : M49TaggedReceipt D, LiteralWitness D r

end Step4PR333IntegrationExpected.S34SourceJoin
