import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedReceiptData

/-!
Additive exact-type challenges for the literal S34 source join.
These statements name the original data structures and formulas directly;
they do not import `S34.JointReceiptCompatibility`, use its theorem types,
or change any frozen December 1 fixture.  They qualify only the new
conditional receivers, not existence of M48/M49 supplier witnesses.
-/

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

namespace Step4PR333Expected.JointReceiptCompatibility

def DefectEighth : Prop :=
  ∀ (P : Parameters) (D : Data P) (r : M49TaggedReceipt D),
    FullDefectCompletion D r.prefix.w.basis.n r.completion.k r.prefix.w.basis.y
      (m49PrefixV D r.prefix) (m49PrefixDelta D r.prefix) (D.b^3/8) 0

def PairedLower : Prop :=
  ∀ (P : Parameters) (D : Data P) (r : M49TaggedReceipt D),
    (D.rowDim:ℝ)*(D.mainHeight-2*(D.logB*D.budget)) ≤
      m49PrefixV D r.prefix + 2*m49PrefixDelta D r.prefix +
        m49Q D r.completion.k + (r.completion.k:ℝ)*m49G D

/-- The literal row tags fix the rational scale; the literal completion
fixes the appended rows, fit twists and common period before embeddings.
The paired matrices share those data and pay the same loss twice. -/
def SourceCompatibility : Prop :=
  ∀ (P : Parameters) (D : Data P) (r : M49TaggedReceipt D),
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

end Step4PR333Expected.JointReceiptCompatibility
