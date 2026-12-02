import Zeta23Arithmetic.Research.Step4Compression.S3.IsotypicDefinitions

noncomputable section
open Matrix Module
open scoped Matrix ComplexOrder BigOperators
namespace Step4PR333Expected.Isotypic
open Zeta23Arithmetic.Research.Step4Compression.S3

def BlockFormula : Prop :=
  ∀ (G : Type) [Group G] [Fintype G]
    (D r : ℕ) (d m : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (d b) × Fin (m b)) ≃ Fin D)
    (U : ∀ b : Fin r, G → Matrix (Fin (d b)) (Fin (d b)) ℂ)
    (P : G → Matrix (Fin D) (Fin D) ℂ),
    (∀ b, 0 < d b) →
    (∀ b s t, U b (s*t) = U b s * U b t) →
    (∀ b s, (U b s)ᴴ * U b s = 1 ∧ U b s * (U b s)ᴴ = 1) →
    (∀ b, MatrixIrreducible (U b)) →
    (∀ b c, b ≠ c → MatrixInequivalent (U b) (U c)) →
    (∀ b c i k s, isotypicSlice e (P s) b c i k =
      U b s * isotypicSlice e (P 1) b c i k * (U c s)ᴴ) →
    (∀ b i k, isotypicSlice e (averageProjection P) b b i k =
      (Matrix.trace (isotypicSlice e (P 1) b b i k) / (d b : ℂ)) •
        (1 : Matrix (Fin (d b)) (Fin (d b)) ℂ)) ∧
    (∀ b c, b ≠ c → ∀ i k,
      isotypicSlice e (averageProjection P) b c i k = 0)

def BlockTail : Prop :=
  ∀ (D r : ℕ) (d m : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (d b) × Fin (m b)) ≃ Fin D)
    (A : Matrix (Fin D) (Fin D) ℂ)
    («λs» : ∀ b, Fin (m b) → ℝ) (μ B : ℝ),
    (∀ b, 0 < d b) → 0 ≤ μ → (∀ b i, 0 ≤ «λs» b i) →
    (∀ a b : (Σ c : Fin r, Fin (d c) × Fin (m c)),
      A (e a) (e b) = if a=b then ((«λs» a.1 a.2.2 / (d a.1:ℝ):ℝ):ℂ) else 0) →
    (∑ b,(d b:ℝ)*(Finset.univ.filter
      (fun i : Fin (m b) => «λs» b i < (d b:ℝ)*μ)).card) ≤ 2*(D:ℝ)/B^2 →
    ∃ (H : Submodule ℂ (Fin D → ℂ)) (S : Matrix (Fin D) (Fin D) ℂ),
      IsRangeProjection S H ∧ (A-μ • S).PosSemidef ∧
      (1-2/B^2)*(D:ℝ) ≤ finrank ℂ H

end Step4PR333Expected.Isotypic
