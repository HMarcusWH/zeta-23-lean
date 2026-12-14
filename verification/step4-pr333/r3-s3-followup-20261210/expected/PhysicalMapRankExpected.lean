import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitDefs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Literal R3 physical-transport expectations on the original maps.

The positive rational scale is the caller's same q throughout. The first
three statements use the original all-twist theta lift. The coordinate
statement uses the exact theta-one range carrier and fixed supplied bases.
It asserts a nonzero complex entry, without asserting a valuation-quotient
pivot, an integral-index bound, or an affordability estimate.

This fixture imports no actual-map-rank or physical-map-rank candidate.
Its source/commit freeze must be recorded separately before candidate entry.
-/
noncomputable section

namespace R3S3Expected.PhysicalMapRank

def RankLower : Prop :=
  ∀ {P : Parameters} (D : Data P) (q : ℚ), 0 < q →
    ∀ (ϑ : D.MFoldTwist) (s : D.G),
      (1 - (5001 / 1000 : ℝ) * (D.b ^ 4)⁻¹) * (Module.finrank ℂ D.Column : ℝ) ≤
        (Module.finrank ℂ
          ((D.Θ ϑ) ∘ₗ ((q : ℂ) • D.projectedPoincare s)).range : ℝ)

def PositiveRank : Prop :=
  ∀ {P : Parameters} (D : Data P) (q : ℚ), 0 < q →
    ∀ (ϑ : D.MFoldTwist) (s : D.G),
      0 < Module.finrank ℂ
        ((D.Θ ϑ) ∘ₗ ((q : ℂ) • D.projectedPoincare s)).range

def NonzeroMap : Prop :=
  ∀ {P : Parameters} (D : Data P) (q : ℚ), 0 < q →
    ∀ (ϑ : D.MFoldTwist) (s : D.G),
      (D.Θ ϑ) ∘ₗ ((q : ℂ) • D.projectedPoincare s) ≠ 0

def ThetaOneCoordinateEntry : Prop :=
  ∀ {P : Parameters} (D : Data P) (q : ℚ), 0 < q →
    ∀ (s : D.G)
      (p : Module.Basis (Fin (Module.finrank ℂ D.ramifiedColumns)) ℂ D.ramifiedColumns)
      (b : Module.Basis (Fin (Module.finrank ℂ D.m47LiftedRows)) ℂ D.m47LiftedRows),
      ∃ (i : Fin (Module.finrank ℂ D.m47LiftedRows))
        (j : Fin (Module.finrank ℂ D.ramifiedColumns)),
        LinearMap.toMatrix p b
          (D.m47LiftMap ∘ₗ ((q : ℂ) • D.projectedPoincare s)) i j ≠ 0

end R3S3Expected.PhysicalMapRank
