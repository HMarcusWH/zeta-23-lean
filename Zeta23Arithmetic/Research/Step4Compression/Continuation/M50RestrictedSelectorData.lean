import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50WideRebaseData

/-! Proposition interfaces for the restricted selector and its schedule. -/

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Actual-source selector on a quadratic window. The positive exponent
α may depend on P, but is fixed before T, A and the requested tolerance. -/
def M50RestrictedSelector : Prop :=
  ∀ P : Parameters, ∃ α : ℝ, 0<α ∧
    ∀ᶠ T : ℝ in atTop, ∀ A ∈ Icc 0 (exp (α*T)),
      ∃ u ∈ Icc T (T^2),
        primeError P.d P.N₀ (exp u)-A*primeError P.d 1 (exp u) ≤
          exp (-T/(2*1e6))

/-- Exact wide admissible endpoint and coefficient envelope at fixed ε. -/
def M50SelectorAt (P : Parameters) (ε : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ A ∈ Icc 0 (x^ε),
    ∃ u ∈ Icc (1e6*log x) (x^(ε/6)),
      primeError P.d P.N₀ (exp u)-A*primeError P.d 1 (exp u) ≤ x^(-1/2:ℝ)

/-- Only some fixed admissible ε for each requested exponent is needed. -/
def M50SelectorSchedule : Prop :=
  ∀ (P : Parameters) (η : ℝ), 0<η →
    ∃ ε : ℝ, 0<ε ∧ ε<1/100 ∧ 5*ε<η ∧ M50SelectorAt P ε

end Zeta23Arithmetic.Research.Step4Compression.Continuation
