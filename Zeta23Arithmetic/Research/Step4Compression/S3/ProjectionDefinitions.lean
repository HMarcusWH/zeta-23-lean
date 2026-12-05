import Mathlib

noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S3

/-- An orthogonal projector in orthonormal coordinates onto the stated
submodule; the equality of ranges is essential. -/
def IsRangeProjection {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (F : Submodule ℂ (Fin d → ℂ)) : Prop :=
  Pᴴ=P ∧ P*P=P ∧ LinearMap.range P.mulVecLin=F

def averageProjection {d : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ i, P i

def spanRanges {d : ℕ} {ι : Type*}
    (R : ι → Submodule ℂ (Fin d → ℂ)) (s : Finset ι) :
    Submodule ℂ (Fin d → ℂ) := ⨆ i ∈ s, R i

end Zeta23Arithmetic.Research.Step4Compression.S3
