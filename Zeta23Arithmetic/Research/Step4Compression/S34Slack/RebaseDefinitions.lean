import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S34Slack.Targets

/-! Relaxed-power supply with actual Data and uniform availability at the
chosen second-scale rebase. Nothing in these definitions proves supply. -/
noncomputable section
open Real Set Filter Parameters Finset Module LevelPlaces.LevelForm
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack

def RelaxedAggregateReceipt (D : Data P) (σ : ℝ) : Prop :=
  ∃ (n k : ℕ) (y : Fin n→D.rows) (V δ J Q g : ℝ),
    0<n ∧ n+k=D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
    V+2*δ≤n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)+J ∧
    FullQuotientCompletion D n k y V δ Q g ∧
    (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+J+Q+k*g-k*D.mainHeight≤
      n*(D.logB^2*D.budget*D.x^σ)

def ValidRebase (D : Data P) (u : ℝ) : Prop :=
  1e12*P.c≤log D.logB ∧ 100*log D.logB≤D.logX ∧
    1e6*D.logX≤u ∧ 1e6*u≤D.logB ∧ 6*log u≤log D.logB

def rebase (D : Data P) (u : ℝ) (h : ValidRebase D u) : Data P :=
  {D with logX₁:=u,scale:=h}

def RelaxedAtScale (P : Parameters) (ε σ x : ℝ) : Prop :=
  ∃ D : Data P, D.x=x ∧ D.logB=x^ε ∧
    (towerDeg D.s:ℝ)/D.logB≤#D.thick ∧
    0<(#D.thick:ℝ) ∧
    (towerDeg D.s:ℝ)/#D.thick≤exp (1e6*D.logX) ∧
    ∀ u∈Icc (1e6*D.logX) ((1e6*D.logX)^2),
      ∃ h : ValidRebase D u, RelaxedAggregateReceipt (rebase D u h) σ

def independent_slack_or_balanced_supplier_relaxed_power_target : Prop :=
  ∀ (P : Parameters), P.N₀=18480 →
    AllowedPrime (⟨P.d,P.d_prime⟩:Nat.Primes) →
    ∀ η>0, ∃ ε σ : ℝ, 0<ε ∧ ε<1/100 ∧ 0≤σ ∧ 6*ε+σ<η ∧
      ∀ᶠ x : ℝ in atTop, RelaxedAtScale P ε σ x

end Zeta23Arithmetic.Research.Step4Compression.S34Slack
