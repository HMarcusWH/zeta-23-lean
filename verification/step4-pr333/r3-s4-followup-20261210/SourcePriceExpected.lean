import Zeta23Arithmetic.New.Columns.SizeEstimates

/-! Literal actual-data numerical expectations. Frozen before their new
proof bodies. These are supplementary bounds, not normalization wrappers. -/
noncomputable section
open Parameters

namespace R3S4FollowupSourcePriceExpected

def levelPrice : Prop :=
  ∀ {P : Parameters} (D : Data P),
    D.allowedLoss D.N * Real.log (D.N : ℝ) ≤
      (480 / D.logB ^ 2) * D.budget

def costRatioAffordable : Prop :=
  ∀ {P : Parameters} (D : Data P),
    128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2) ≤ 1

end R3S4FollowupSourcePriceExpected
