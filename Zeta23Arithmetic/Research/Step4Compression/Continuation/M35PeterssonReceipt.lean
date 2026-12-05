import Zeta23Arithmetic.New.Endgame.ShortAndEnough

/-! Original M35 Petersson half-coverage receipt in a statement-only module.
Its bytes come from M35PhysicalEnergy in the M35 archive, SHA-256
e4e3ba93e4c41da7fe38a6c51a1e3aa854bef120b012bbd8c43f8d21c9eba320.
The actual theta-lift metric comparison is a separate proof input. -/

noncomputable section
open Module Fintype Submodule LinearMap
open scoped InnerProductSpace BigOperators Fint
namespace Data
variable {P} (D : Data P)

/-- Strengthened M28 receipt: the half-threshold holds in the actual
Petersson metric, with no arbitrary coordinate equivalence. -/
set_option synthInstance.maxHeartbeats 200000 in
def M35PeterssonHalfReceipt : Prop :=
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  0<D.rowDim ∧ 0<finrank ℂ D.Column ∧ 1000≤D.b ∧
  ∃ H : Submodule ℂ D.rows,
    (1-81/D.b^4)*(D.rowDim:ℝ)≤finrank ℂ H ∧
    ∀ z : D.rows, ((finrank ℂ D.Column:ℝ)/(2*D.rowDim))*‖H.starProjection (𝕜 := ℂ) z‖^2≤
      (∑ s : D.G,‖(fun K : Submodule ℂ D.rows => K.starProjection (𝕜 := ℂ) z) (D.projectedPoincare s).range‖^2)/(card D.G:ℝ)

end Data
