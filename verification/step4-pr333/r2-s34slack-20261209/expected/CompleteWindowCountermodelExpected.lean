import Zeta23.Step4Compression.Common.Definitions
import Zeta23.Step4Compression.Analytic.GWIN.FixedPrimeTail

/-! Literal analytic-countermodel expectations, frozen before candidate source.
The explicit lambda is independent of the proposed counterError definition.
No assertion about actual primeError or an IsPolar instance is made. -/
namespace S34SlackR2CountermodelExpected
open Zeta23.Step4Compression.Common Filter Set Real
noncomputable section

def EighthPowerTail : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    |x ^ (-(1 / 8) : ℝ) * (Real.sin (Real.pi * Real.log x)) ^ 2| ≤
      C * x ^ (-(1 / 8) : ℝ)

def SignedSelector : Prop :=
  ∀ (T : ℝ), 2 ≤ T →
    ∃ u ∈ Icc T (T ^ 2), ∀ A ∈ Icc 0 (Real.exp T),
      (Real.exp u) ^ (-(1 / 8) : ℝ) *
          (Real.sin (Real.pi * Real.log (Real.exp u))) ^ 2 - A * 0 ≤ Real.exp (-T)

def CofinalBalancedZeros : Prop :=
  ∀ (s : ℝ), 0 < s → ∀ B : ℝ, ∃ x : ℝ, max B 2 ≤ x ∧
    balancedResidualAt
      (fun z : ℝ => z ^ (-(1 / 8) : ℝ) * (Real.sin (Real.pi * Real.log z)) ^ 2)
      (fun _ : ℝ => 0) 1 s x

def CompleteWindowFailure : Prop :=
  ∀ (s C Y : ℝ), 0 < s → s < 3 / 8 → 0 < C → Real.exp 2 ≤ Y →
    C < Y ^ (3 / 8 - s) →
    ∃ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)),
      ¬ balancedResidualAt
        (fun z : ℝ => z ^ (-(1 / 8) : ℝ) * (Real.sin (Real.pi * Real.log z)) ^ 2)
        (fun _ : ℝ => 0) C s x

def EventualCompleteWindowFailure : Prop :=
  ∀ (s C : ℝ), 0 < s → s < 3 / 8 → 0 < C →
    ∀ᶠ Y : ℝ in atTop, ∃ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)),
      ¬ balancedResidualAt
        (fun z : ℝ => z ^ (-(1 / 8) : ℝ) * (Real.sin (Real.pi * Real.log z)) ^ 2)
        (fun _ : ℝ => 0) C s x

def BoundaryCompleteWindows : Prop :=
  ∀ (s : ℝ), 3 / 8 ≤ s → ∀ x : ℝ, 2 ≤ x →
    balancedResidualAt
      (fun z : ℝ => z ^ (-(1 / 8) : ℝ) * (Real.sin (Real.pi * Real.log z)) ^ 2)
      (fun _ : ℝ => 0) 1 s x

end
end S34SlackR2CountermodelExpected
