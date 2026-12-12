import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35InvariantSplit
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Interfaces for the M43 eigencopy and equivalence-class constructions. -/

noncomputable section

open Module Submodule LinearMap

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

section Restriction

variable {G W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- Restrict the true representation to a known invariant subspace. -/
def m43Restrict (rho : G →* End ℂ W) (F : Submodule ℂ W)
    (hF : M35Invariant rho F) : G →* End ℂ F where
  toFun g := (rho g).restrict (hF g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change rho 1 (x : W) = (x : W)
    rw [map_one, Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change rho (g * h) (x : W) = rho g (rho h (x : W))
    rw [map_mul, Module.End.mul_apply]

end Restriction

section Intertwiner

variable {G X Y : Type*} [Group G]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]

def M43Equivalent (r : G →* End ℂ X) (s : G →* End ℂ Y) : Prop :=
  ∃ L : X ≃ₗ[ℂ] Y, ∀ g x,L (r g x)=s g (L x)

end Intertwiner

section Grouping

variable {G W J : Type*} [Group G] [Fintype J] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
variable (F : J → Submodule ℂ W) (R : ∀ j, G →* End ℂ (F j))

/-- Exact finite partition; each multiplicity label denotes one copy.
No eigenvalue count or positive partial trace occurs in this witness. -/
structure M43Grouping where
  r : ℕ
  m : Fin r → ℕ
  rep : Fin r → J
  copies : (Σ b : Fin r,Fin (m b)) ≃ J
  m_pos : ∀ b,0<m b
  iso : ∀ b i,F (rep b) ≃ₗᵢ[ℂ] F (copies ⟨b,i⟩)
  equivariant : ∀ b i g x,iso b i (R (rep b) g x)=R (copies ⟨b,i⟩) g (iso b i x)
  distinct : ∀ b c,b≠c → ¬M43Equivalent (R (rep b)) (R (rep c))

end Grouping

end Zeta23Arithmetic.Research.Step4Compression.Continuation
