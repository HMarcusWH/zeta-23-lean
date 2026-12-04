import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43EigenGroupingDefs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! M43: transport one orthonormal basis per irreducible type to all
of its actual copies. The resulting single basis diagonalizes A. -/
noncomputable section
open Module Submodule Finset LinearMap OrthonormalBasis
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {G W J : Type*} [Group G] [Fintype J] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : J → Submodule ℂ W} {R : ∀ j,G →* End ℂ (F j)}
variable (B : M43Grouping F R)

def m43Dim (b : Fin B.r) : ℕ := finrank ℂ (F (B.rep b))
abbrev M43Labels := Σ b : Fin B.r,Fin (m43Dim B b) × Fin (B.m b)
def m43Copy (a : M43Labels B) : J := B.copies ⟨a.1,a.2.2⟩
def m43Vector (a : M43Labels B) : W :=
  (B.iso a.1 a.2.2 (stdOrthonormalBasis ℂ (F (B.rep a.1)) a.2.1):F (m43Copy B a))

end Zeta23Arithmetic.Research.Step4Compression.Continuation
