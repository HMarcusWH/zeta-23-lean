import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitDefs
import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

/-! Independently stated physical covariance obligations from M47.
The final proposition is the local M47 receipt. S3.08 stays open. -/
open Module Matrix Space ComplexInnerProductSpace Submodule LinearMap
open scoped InnerProductSpace Matrix BigOperators
open Zeta23Arithmetic.Research.Step4Compression.S3

namespace Step4PR333Expected.M47PhysicalCovariance

def ThetaInjective : Prop := ∀ {P} (D : Data P), Function.Injective (D.Θ 1)

def LiftMapInjective : Prop := ∀ {P} (D : Data P), Function.Injective D.m47LiftMap

def LiftedDimension : Prop := ∀ {P} (D : Data P), finrank ℂ D.m47LiftedRows = D.rowDim

def GoodProjectorCommutes : Prop := ∀ {P} (D : Data P) (s : D.G)
    (x : D.principalForms (D.spaceY 0)),
    let R := (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀
    R (D.principalRep _ s x) = D.principalRep _ s (R x)

def ActualRowAction : Prop := ∀ {P} (D : Data P) (s : D.G) (x : D.rows),
    (D.m47RowRep s x).1 = D.principalRep (D.spaceY 0) s x.1

def ActualOrbitMaps : Prop := ∀ {P} (D : Data P) (s : D.G),
    D.projectedPoincare s = (D.m47RowRep s).comp (D.projectedPoincare 1)

def PrincipalMetricInvariant : Prop := ∀ {P} (D : Data P) (s : D.G)
    (x y : D.principalForms (D.spaceY 0)),
    ⟪D.iotaAtLevel 1 (D.principalRep _ s x), D.iotaAtLevel 1 (D.principalRep _ s y)⟫_ℂ =
      ⟪D.iotaAtLevel 1 x, D.iotaAtLevel 1 y⟫_ℂ

def RowMetricInvariant : Prop := ∀ {P} (D : Data P) (s : D.G) (x y : D.rows),
    ⟪D.Θ 1 (D.m47RowRep s x), D.Θ 1 (D.m47RowRep s y)⟫_ℂ = ⟪D.Θ 1 x, D.Θ 1 y⟫_ℂ

def LiftIntertwines : Prop := ∀ {P} (D : Data P) (s : D.G) (x : D.rows),
    D.m47PhysicalRep s (D.m47LiftMap x) = D.m47LiftMap (D.m47RowRep s x)

def PhysicalUnitary : Prop := ∀ {P} (D : Data P) (s : D.G) (x y : D.m47LiftedRows),
    ⟪D.m47PhysicalRep s x, D.m47PhysicalRep s y⟫_ℂ = ⟪x, y⟫_ℂ

def PhysicalRangeCovariance : Prop := ∀ {P} (D : Data P) (s : D.G),
    ((D.projectedPoincare s).range).map D.m47LiftMap =
      (((D.projectedPoincare 1).range).map D.m47LiftMap).map (D.m47PhysicalRep s)

def ProposedCovarianceReceipt : Prop := ∀ {P} (D : Data P),
    ∃ (coordinates : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ))
      (projector action : D.G → Matrix (Fin D.rowDim) (Fin D.rowDim) ℂ),
      (∀ x y : D.rows, (∑ i, star (coordinates x i) * coordinates y i) = ⟪D.Θ 1 x, D.Θ 1 y⟫_ℂ) ∧
      (∀ s, IsRangeProjection (projector s)
        ((D.projectedPoincare s).range.map coordinates.toLinearMap)) ∧
      action 1 = 1 ∧ (∀ s t, action (s * t) = action s * action t) ∧
      (∀ s, (action s)ᴴ * action s = 1 ∧ action s * (action s)ᴴ = 1) ∧
      (∀ s, projector s = action s * projector 1 * (action s)ᴴ)

end Step4PR333Expected.M47PhysicalCovariance
