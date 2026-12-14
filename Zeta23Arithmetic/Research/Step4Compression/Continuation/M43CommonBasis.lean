import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CommonBasisCore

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

lemma m43_basis_apply (horth : ∀ j k,j≠k → F j≤(F k)ᗮ)
    (hspan : (⨆ j,F j)=⊤) (a : M43Labels B) :
    m43Basis B horth hspan a=m43Vector B a := by
  simp [m43Basis]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
