import Zeta23Arithmetic.New.Endgame.ShortAndEnough

/-!
Supplemental S3.08 expectation, authored from the reviewed S3 specification
and M43 physical-metric requirements. This is a new review candidate, not a
retrospective replacement for any frozen fixture. It imports the retained
source definitions and contains neither a supplier nor a candidate alias.

The projection predicate is written out: Hermitian, idempotent and with the
range of the actual ramified Poincare map in the same coordinates.
-/
noncomputable section
open Matrix Module Finset LinearMap
open scoped Matrix ComplexOrder BigOperators InnerProductSpace

namespace Step4PR333Expected.S3SourceCovariance

def Covariance : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ (e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
      (Q U : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ),
      (∀ x y : D.rows,
        (∑ i, star (e x i) * e y i) = ⟪D.Θ 1 x, D.Θ 1 y⟫_ℂ) ∧
      (∀ s,
        (Q s)ᴴ = Q s ∧ Q s * Q s = Q s ∧
        LinearMap.range (Q s).mulVecLin =
          (D.projectedPoincare s).range.map e.toLinearMap) ∧
      U 1 = 1 ∧
      (∀ s t, U (s * t) = U s * U t) ∧
      (∀ s, (U s)ᴴ * U s = 1 ∧ U s * (U s)ᴴ = 1) ∧
      ∀ s, Q s = U s * Q 1 * (U s)ᴴ

end Step4PR333Expected.S3SourceCovariance
