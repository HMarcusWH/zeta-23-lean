import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise

/-! Independent literal expectation, frozen before the R3 proof source.
The layers are images of scalar multiples in module quotients. No DVR,
uniformizer, residue-field dimension, or finite-presentation premise is used. -/
noncomputable section
open Submodule
open scoped Pointwise

namespace R3B051B052Expected

def quotientImageFiltration : Prop :=
  ∀ {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W]
    (A K : Submodule R V) (N : Submodule R W) (f : V →ₗ[R] W)
    (hK : K ≤ N.comap f) (a b : R),
    let L := K ⊔ f.ker ⊔ b • A
    let T := N ⊔ b • A.map f
    ∃ g : (V ⧸ L) →ₗ[R] (W ⧸ T),
      (∀ x, g (L.mkQ x) = T.mkQ (f x)) ∧
      g.ker = (T.comap f).map L.mkQ ∧
      g.range = f.range.map T.mkQ ∧
      ((a • A).map L.mkQ).map g = (a • A.map f).map T.mkQ

end R3B051B052Expected
