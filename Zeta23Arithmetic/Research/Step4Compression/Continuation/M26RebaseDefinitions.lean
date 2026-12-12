import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RebaseDefinitions

/-! Definition-only local continuation. No supplier assertion. -/
noncomputable section
open Real Set Filter Finset Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The first-scale witness is fixed before the choice of u. -/
def UniformFirstScale (P : Parameters) (ε x : ℝ) : Prop :=
  ∃ D : Data P, D.x=x ∧ D.logB=x^ε ∧
    (towerDeg D.s:ℝ)/D.logB≤#D.thick ∧ 0<(#D.thick:ℝ) ∧
    (towerDeg D.s:ℝ)/#D.thick≤exp (1e6*D.logX) ∧
    ∀ u∈Icc (1e6*D.logX) ((1e6*D.logX)^2), ValidRebase D u

/-- The stronger remainder supply is explicitly a premise, not a proof. -/
def TwelveRemainderSupply : Prop :=
  ∀ (P : Parameters) (D : Data P), D.m*D.remainder≤12*(D.logB*D.budget)

/-- Exact source-balanced inequality at every sufficiently late first scale. -/
def ParameterBalanced : Prop :=
  ∀ (P : Parameters) (s : ℝ), 0<s → ∃ C : ℝ, 0<C ∧
    ∀ᶠ x : ℝ in atTop, 2≤x ∧ balancedResidualAt
      (primeError P.d P.N₀) (primeError P.d 1) C s x

/-- Full tolerance family with a threshold allowed to depend on d and η. -/
def AllowedToleranceUpper : Prop :=
  ∀ d : Nat.Primes, AllowedPrime d → ∀ η : ℝ, 0<η →
    ∀ᶠ x : ℝ in atTop, primeError (d:ℕ) 18480 x≤x^(-1/2+η)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
