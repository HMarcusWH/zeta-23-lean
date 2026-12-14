import Zeta23Arithmetic.Research.Step4Compression.S34Slack.RebaseDefinitions

noncomputable section
open Real Set Filter Parameters
open scoped Finset
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Step4PR333Expected.Rebase

def PaidPower : Prop :=
  ∀ (P : Parameters) (D : Data P) (σ : ℝ), 0≤σ →
    RelaxedAggregateReceipt D σ → D.m*D.remainder≤D.logB^2*D.budget*D.x^σ

def S34S02 : Prop :=
  ∀ (P : Parameters) (D : Data P) (ε σ : ℝ), 0<ε → 0≤σ →
    D.logB=D.x^ε → (towerDeg D.s:ℝ)/D.logB≤#D.thick →
    0<(D.a:ℝ) → 0<(#D.thick:ℝ) →
    D.m*D.remainder≤D.logB^2*D.budget*D.x^σ →
    primeError P.d P.N₀ D.x₁-(towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 D.x₁≤
      exp (-(1e6*D.logX)) →
    primeError P.d P.N₀ D.x ≤
      (P.N₀.totient:ℝ)*D.x^(-1/2+6*ε+σ)+D.x^(-10^6:ℝ)

def GWIN07 : Prop :=
  ∀ (P : Parameters) (ε σ : ℝ), 0<ε → 0≤σ →
    (∀ᶠ x : ℝ in atTop, RelaxedAtScale P ε σ x) →
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x≤
      (P.N₀.totient:ℝ)*x^(-1/2+6*ε+σ)+x^(-10^6:ℝ)

def PowerC : Prop :=
  independent_slack_or_balanced_supplier_relaxed_power_target → RiemannHypothesis

end Step4PR333Expected.Rebase
