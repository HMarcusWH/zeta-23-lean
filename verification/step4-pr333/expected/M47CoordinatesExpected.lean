import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The three orthonormal-coordinate interfaces used by the direct M47
spectral witness, written in Mathlib's basis and matrix operations. -/
noncomputable section
open Matrix Finset Submodule LinearMap OrthonormalBasis
open scoped InnerProductSpace BigOperators Matrix

namespace M47CoordinatesExpected

def Inner : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ W) (x y : W),
      (∑ i, star (b.toBasis.equivFun x i) * b.toBasis.equivFun y i) = ⟪x, y⟫_ℂ

def Action : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ W)
    (T : Module.End ℂ W) (x : W),
      (T.toMatrix b.toBasis b.toBasis).mulVecLin (b.toBasis.equivFun x) =
        b.toBasis.equivFun (T x)

def Projection : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ W)
    (F : Submodule ℂ W),
      let P := F.starProjection.toLinearMap.toMatrix b.toBasis b.toBasis
      Pᴴ = P ∧ P * P = P ∧
        LinearMap.range P.mulVecLin = F.map b.toBasis.equivFun.toLinearMap

end M47CoordinatesExpected
