import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35PeterssonReceipt

/-! The archived M35 lifted energy statements use the actual theta range.
The carrier and linear map agree with the retained M47 covariance interface. -/
noncomputable section
open Module Fintype Submodule LinearMap
open scoped InnerProductSpace BigOperators Fint
namespace Data
variable {P} (D : Data P)

/-- Theta range with the inherited Petersson inner product. -/
abbrev m35LiftedRows := D.m47LiftedRows

abbrev m35LiftMap : D.rows →ₗ[ℂ] D.m35LiftedRows := D.m47LiftMap

/-- The original linear equivalence onto the actual theta range. -/
abbrev m35LiftEquiv : D.rows ≃ₗ[ℂ] D.m35LiftedRows := D.m47LiftEquiv

/-- The actual lifted-space receipt, retaining the stronger 0.495*c/d
threshold and the same high-space dimension. -/
def M35LiftedEnergyReceipt : Prop :=
  0<D.rowDim ∧ 0<finrank ℂ D.Column ∧ 1000≤D.b ∧
  ∃ H : Submodule ℂ D.m35LiftedRows,
    (1-81/D.b^4)*(D.rowDim:ℝ)≤finrank ℂ H ∧
    ∀ z : D.m35LiftedRows,
      ((99:ℝ)/200)*((finrank ℂ D.Column:ℝ)/D.rowDim)*‖H.starProjection z‖^2≤
        (∑ s : D.G,‖(((D.projectedPoincare s).range).map D.m35LiftMap).starProjection (𝕜 := ℂ) z‖^2)/(card D.G:ℝ)

end Data
