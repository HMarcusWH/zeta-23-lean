import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50WideRebaseData

/-! Statements for the five actual widened-rebase and paid-residual receivers. -/

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M50WideRebase

def FullRebaseInterval : Prop :=
  ∀ (P : Parameters) (D : Data P), 0 < D.logX →
    ∀ u ∈ Icc (1e6 * D.logX) D.logX₁, ValidRebase D u

def FirstScaleExists : Prop :=
  ∀ (P : Parameters) (ε : ℝ), 0 < ε → ε < 1/100 →
    ∀ᶠ x : ℝ in atTop, M50WideFirstScale P ε x

def ProjectsToUniform : Prop :=
  ∀ (P : Parameters) (ε x : ℝ), M50WideFirstScale P ε x → UniformFirstScale P ε x

def PaidResidual : Prop :=
  ∀ (P : Parameters) (D : Data P) (ε K : ℝ), 0 ≤ K → D.logB = D.x^ε →
    (towerDeg D.s : ℝ) / D.logB ≤ #D.thick → 0 < (#D.thick : ℝ) →
    (D.m : ℝ) * D.remainder ≤ K * (D.logB * D.budget) →
    primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁ +
      ((towerDeg D.s : ℝ) / #D.thick) * primeError P.d 1 D.x₁ ≤
      (K * (P.N₀.totient : ℝ)) * D.x^(-1/2 + 5 * ε)

def PaidResidualExact : Prop :=
  ∀ (P : Parameters) (D : Data P) (K : ℝ), 0 < (#D.thick : ℝ) →
    (D.m : ℝ) * D.remainder ≤ K * (D.logB * D.budget) →
    primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁ +
      ((towerDeg D.s : ℝ) / #D.thick) * primeError P.d 1 D.x₁ ≤
      ((towerDeg D.s : ℝ) / #D.thick) * (K * (P.N₀.totient : ℝ)) * D.logB^4 / D.m

end Step4PR333Expected.M50WideRebase
