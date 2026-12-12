import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section
open Matrix Module
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S3

/-- Irreducibility of the actual coordinate action, not an assumption
about its averaging operator. -/
def MatrixIrreducible {G : Type} {d : ℕ}
    (U : G → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ F : Submodule ℂ (Fin d → ℂ),
    (∀ g x, x ∈ F → (U g).mulVecLin x ∈ F) → F = ⊥ ∨ F = ⊤

/-- Inequivalence of two coordinate representations. -/
def MatrixInequivalent {G : Type} {d e : ℕ}
    (U : G → Matrix (Fin d) (Fin d) ℂ)
    (V : G → Matrix (Fin e) (Fin e) ℂ) : Prop :=
  ¬ ∃ L : (Fin e → ℂ) ≃ₗ[ℂ] (Fin d → ℂ),
    ∀ g x, (U g).mulVecLin (L x) = L ((V g).mulVecLin x)

/-- A slice between two multiplicity coordinates of an orthogonal
isotypic realization. Multiplicity labels are not collapsed. -/
def isotypicSlice {D r : ℕ} {d m : Fin r → ℕ}
    (e : (Σ b : Fin r, Fin (d b) × Fin (m b)) ≃ Fin D)
    (A : Matrix (Fin D) (Fin D) ℂ)
    (b c : Fin r) (i : Fin (m b)) (k : Fin (m c)) :
    Matrix (Fin (d b)) (Fin (d c)) ℂ :=
  fun v w => A (e ⟨b,(v,i)⟩) (e ⟨c,(w,k)⟩)

end Zeta23Arithmetic.Research.Step4Compression.S3
