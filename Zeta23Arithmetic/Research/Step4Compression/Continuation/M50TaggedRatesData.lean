import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedReceiptData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50WideRebaseData

/-! Literal tagged-supply and signed-rate propositions for actual rebased data. -/

noncomputable section
open Real Set Filter Finset Module Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

def M50TaggedSupply : Prop := ∀ (P : Parameters) (D : Data P), Nonempty (M49TaggedReceipt D)

def M50WideTaggedScale (P : Parameters) (ε x : ℝ) : Prop :=
  ∃ D : Data P, D.x = x ∧ D.logB = x^ε ∧ D.logX₁ = x^(ε/6) ∧
    (1e6*D.logX)^2 ≤ D.logX₁ ∧ (towerDeg D.s:ℝ)/D.logB ≤ #D.thick ∧
    0 < (#D.thick:ℝ) ∧ (towerDeg D.s:ℝ)/#D.thick ≤ D.logB ∧
    (towerDeg D.s:ℝ)/#D.thick ≤ exp (1e6*D.logX) ∧
    ∀ u ∈ Icc (1e6*D.logX) D.logX₁,
      ∃ hv : ValidRebase D u, Nonempty (M49TaggedReceipt (rebase D u hv))

/-- Selector-free rate. A is fixed before u and keeps the tighter envelope. -/
def M50WideRateAt (P : Parameters) (ε x : ℝ) : Prop :=
  2 ≤ x ∧ (1e6*log x)^2 ≤ x^(ε/6) ∧
  ∃ A : ℝ, 0 ≤ A ∧ A ≤ x^ε ∧ A ≤ exp (1e6*log x) ∧
    ∀ u ∈ Icc (1e6*log x) (x^(ε/6)),
      primeError P.d P.N₀ x-primeError P.d P.N₀ (exp u)+A*primeError P.d 1 (exp u) ≤
        ((23/2:ℝ)*(P.N₀.totient:ℝ))*x^(-1/2+5*ε)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
