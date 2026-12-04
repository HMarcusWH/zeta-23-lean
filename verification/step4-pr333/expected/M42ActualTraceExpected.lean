import Zeta23Arithmetic.New.Endgame.ShortAndEnough
import Zeta23Arithmetic.Research.Step4Compression.S3.Targets

/-! Statement-only fixtures for the literal unramified and ramified row tests. -/
noncomputable section
open Filling Module Submodule Finset LinearMap Parameters Real Complex Fint Fintype
open scoped InnerProductSpace BigOperators

namespace Step4PR333Expected.M42ActualTrace

def UnramifiedTrace : Prop :=
  ∀ {P} (D : Data P),
    0 < D.rowDim ∧ 0 < finrank ℂ D.Column ∧
    ∀ (n : ℕ) (z : Fin n → D.rows), Orthonormal ℂ z →
      ((finrank ℂ D.Column : ℝ) / D.rowDim) * ((n : ℝ) -
        Real.sqrt (19 * (D.b ^ 4)⁻¹ * D.rowDim * n) - (D.b ^ 4)⁻¹ * D.rowDim) ≤
      (∑ s : D.G, ∑ j,
        ‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (D.goodProjTranslate s ∘ₗ D.poincare).range‖ ^ 2) /
        (Fintype.card D.G : ℝ)

def RamifiedRangeLoss : Prop :=
  ∀ {P} (D : Data P) (s : D.G),
    (D.projectedPoincare s).range ≤ (D.goodProjTranslate s ∘ₗ D.poincare).range ∧
    ((finrank ℂ (D.goodProjTranslate s ∘ₗ D.poincare).range : ℝ) -
      finrank ℂ (D.projectedPoincare s).range) ≤
      (finrank ℂ D.Column : ℝ) / (1000 * D.b ^ 4)

def RamifiedTrace : Prop :=
  ∀ {P} (D : Data P),
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    0 < D.rowDim ∧ 0 < finrank ℂ D.Column ∧ 1000 ≤ D.b ∧
    ∀ (n : ℕ) (z : Fin n → D.rows), Orthonormal ℂ z →
      ((finrank ℂ D.Column : ℝ) / D.rowDim) * ((n : ℝ) -
        Real.sqrt (19 * (D.b ^ 4)⁻¹ * D.rowDim * n) -
        (1001 / 1000 : ℝ) * (D.b ^ 4)⁻¹ * D.rowDim) ≤
      (∑ s : D.G, ∑ j, ‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) (z j)) (D.projectedPoincare s).range‖ ^ 2) /
        (Fintype.card D.G : ℝ)

end Step4PR333Expected.M42ActualTrace
