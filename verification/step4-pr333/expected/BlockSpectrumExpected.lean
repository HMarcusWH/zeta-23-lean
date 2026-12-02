import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

noncomputable section
open Matrix Module Finset
open scoped Matrix ComplexOrder BigOperators
namespace Step4PR333Expected.BlockSpectrum
open Zeta23Arithmetic.Research.Step4Compression.S3

def AveragedConjugation : Prop :=
  ∀ (d : ℕ) (I : Type) [Fintype I] (U : I → Matrix (Fin d) (Fin d) ℂ)
    (P : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d),
    averageProjection (fun s => U s * P * (U s)ᴴ) i j =
      ∑ a : Fin d, ∑ b : Fin d,
        P a b * ((Fintype.card I : ℝ)⁻¹ •
          (∑ s : I, U s i a * star (U s j b)))

def DiagonalCoverage : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) («λs» : Fin d → ℝ)
    (μ b : ℝ),
    0 ≤ μ → (∀ i, 0 ≤ «λs» i) →
    A = Matrix.diagonal (fun i => («λs» i : ℂ)) →
    ((Finset.univ.filter (fun i : Fin d => «λs» i < μ)).card:ℝ) ≤ 2*(d:ℝ)/b^2 →
    ∃ (H : Submodule ℂ (Fin d → ℂ)) (S : Matrix (Fin d) (Fin d) ℂ),
      IsRangeProjection S H ∧ (A-μ • S).PosSemidef ∧
      (1-2/b^2)*(d:ℝ) ≤ finrank ℂ H

end Step4PR333Expected.BlockSpectrum
