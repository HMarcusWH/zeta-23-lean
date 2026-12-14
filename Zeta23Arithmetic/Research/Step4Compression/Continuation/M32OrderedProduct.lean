import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The literal ordered product A_0 A_1 ... A_(m-1).
This order matches the triangle recursion; do not commute the factors. -/
def m32OrderedProduct (A : ℕ → W →ₗ[ℂ] W) : ℕ → W →ₗ[ℂ] W
  | 0 => LinearMap.id
  | n+1 => (m32OrderedProduct A n).comp (A n)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
