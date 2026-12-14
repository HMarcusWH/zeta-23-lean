import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! M43: exact orthonormal coordinates, unitary matrices, invariant masks
and projection covariance. The Pi carrier is used algebraically only;
no Pi sup norm is substituted for the physical Hilbert norm. Uncompiled. -/
noncomputable section
open Module Matrix Finset Submodule LinearMap OrthonormalBasis
open scoped InnerProductSpace Matrix BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {n : ℕ}
variable (b : OrthonormalBasis (Fin n) ℂ W)

def m43Coord : W ≃ₗ[ℂ] (Fin n → ℂ) := b.toBasis.equivFun
def m43Matrix (T : End ℂ W) : Matrix (Fin n) (Fin n) ℂ := T.toMatrix b.toBasis b.toBasis

end Zeta23Arithmetic.Research.Step4Compression.Continuation
