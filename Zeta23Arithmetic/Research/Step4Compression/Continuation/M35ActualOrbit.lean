import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35ActualOrbitDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitCore

/-! Source-derived M35 API on the same attributed M47 orbit. -/
noncomputable section
open Module Matrix Finset Fintype Submodule LinearMap
open scoped InnerProductSpace Matrix BigOperators
open Space LevelPlaces ComplexInnerProductSpace
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} (D : Data P)

lemma m35_good_commute (s : D.G) (x : D.principalForms (D.spaceY 0)) :
    let R := (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀
    R (D.principalRep _ s x)=D.principalRep _ s (R x) :=
  D.m47_good_commute s x

lemma m35_row_rep_coe (s : D.G) (x : D.rows) :
    (D.m35RowRep s x).1=D.principalRep (D.spaceY 0) s x.1 :=
  D.m47_row_rep_coe s x

lemma m35_actual_orbit_maps (s : D.G) :
    D.projectedPoincare s=(D.m35RowRep s).comp (D.projectedPoincare 1) :=
  D.m47_actual_orbit_maps s

lemma m35_principal_metric_invariant (s : D.G) (x y : D.principalForms (D.spaceY 0)) :
    ⟪D.iotaAtLevel 1 (D.principalRep _ s x),D.iotaAtLevel 1 (D.principalRep _ s y)⟫_ℂ =
      ⟪D.iotaAtLevel 1 x,D.iotaAtLevel 1 y⟫_ℂ :=
  D.m47_principal_metric_invariant s x y

lemma m35_row_metric_invariant (s : D.G) (x y : D.rows) :
    ⟪D.Θ 1 (D.m35RowRep s x),D.Θ 1 (D.m35RowRep s y)⟫_ℂ =
      ⟪D.Θ 1 x,D.Θ 1 y⟫_ℂ :=
  D.m47_row_metric_invariant s x y

lemma m35_physical_rep_apply (s : D.G) (x : D.rows) :
    D.m35PhysicalRep s (D.m35LiftMap x)=D.m35LiftMap (D.m35RowRep s x) :=
  D.m47_physical_rep_apply s x

lemma m35_physical_unitary (s : D.G) (x y : D.m35LiftedRows) :
    ⟪D.m35PhysicalRep s x,D.m35PhysicalRep s y⟫_ℂ=⟪x,y⟫_ℂ :=
  D.m47_physical_unitary s x y

lemma m35_physical_range_covariance (s : D.G) :
    ((D.projectedPoincare s).range).map D.m35LiftMap =
      (((D.projectedPoincare 1).range).map D.m35LiftMap).map (D.m35PhysicalRep s) :=
  D.m47_physical_range_covariance s

end Data
