import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26RebaseDefinitions

/-! Actual-data propositions for the full rebase interval. -/

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

def M50WideFirstScale (P : Parameters) (ε x : ℝ) : Prop :=
  ∃ D : Data P, D.x = x ∧ D.logB = x^ε ∧ D.logX₁ = x^(ε/6) ∧
    (1e6*D.logX)^2 ≤ D.logX₁ ∧ (towerDeg D.s:ℝ)/D.logB ≤ #D.thick ∧
    0 < (#D.thick:ℝ) ∧ (towerDeg D.s:ℝ)/#D.thick ≤ D.logB ∧
    (towerDeg D.s:ℝ)/#D.thick ≤ exp (1e6*D.logX) ∧
    ∀ u ∈ Icc (1e6*D.logX) D.logX₁, ValidRebase D u

end Zeta23Arithmetic.Research.Step4Compression.Continuation
