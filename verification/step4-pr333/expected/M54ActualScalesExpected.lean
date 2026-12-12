import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData

/-! Statement-only M54 fixtures for the literal admissible data scale,
opposite-weight hook, square cost and near-quadratic per-row price. -/
noncomputable section

open Real Fintype Finset Matrix Module Space Data Parameters
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace M54ActualScalesExpected

def DataClock : Prop :=
  ∀ {P : Parameters} (D : Data P), (1000000000000 : ℝ) * D.logX ≤ D.logB

def ActualHook : Prop :=
  ∀ {P : Parameters} (D : Data P),
    (hookNumber (D.endWeightData false).1 (rankAt (D.Y D.m)) : ℝ) ≤
      exp (D.x ^ 99 * D.b ^ 2)

def SquareCost : Prop :=
  ∀ {P : Parameters} (D : Data P), m49G D ≤ 240 * D.b

def ActualPrice : Prop :=
  ∀ {P : Parameters} (D : Data P),
    D.x ^ 99 + 3 * D.x ^ 200 * D.b ^ 2 + m49G D ≤
      D.b ^ 2 * exp ((202 / 1000000000000 : ℝ) * D.logB)

end M54ActualScalesExpected
