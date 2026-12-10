import Zeta23Arithmetic.New.Endgame.ShortAndEnough

/-!
R3 S3 independent literal expectation. Authored and frozen before the new
actual-map rank candidate. This is a proposed supplemental interface for
R3-02's physical-map nonzero/pivot prerequisite, not a new original contract.
It uses the actual projected Poincare map, without a coordinate substitute.
-/
noncomputable section

namespace R3S3Expected.ActualMapRank

def RankLower : Prop :=
  ∀ {P : Parameters} (D : Data P) (s : D.G),
    (1 - (5001 / 1000 : ℝ) * (D.b ^ 4)⁻¹) * (Module.finrank ℂ D.Column : ℝ) ≤
      (Module.finrank ℂ (D.projectedPoincare s).range : ℝ)

def PositiveRank : Prop :=
  ∀ {P : Parameters} (D : Data P) (s : D.G),
    0 < Module.finrank ℂ (D.projectedPoincare s).range

def NonzeroMap : Prop :=
  ∀ {P : Parameters} (D : Data P) (s : D.G), D.projectedPoincare s ≠ 0

end R3S3Expected.ActualMapRank
