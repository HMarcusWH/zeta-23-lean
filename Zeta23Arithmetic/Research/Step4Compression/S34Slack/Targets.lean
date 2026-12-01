import Zeta23.Step4Compression.Weighted.S1.Targets

/-! Actual same-prime balanced-window target. A_x is selected before u. -/
namespace Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
noncomputable section

def balanced_residual (d : Nat.Primes) (M : ℕ) [NeZero M] (s C x : ℝ) : Prop :=
  0 < s ∧ 0 < C ∧ 2 ≤ x ∧
  balancedResidualAt (primeError (d : ℕ) M) (primeError (d : ℕ) 1) C s x

def balancedGood (s : ℝ) (d : Nat.Primes) : Prop :=
  AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
    max B 2 ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), balanced_residual d 18480 s C x

def independent_slack_or_balanced_supplier_balanced_windows_target : Prop :=
  ∀ s : ℝ, 0 < s → CountRich {d | balancedGood s d}

end
end Zeta23Arithmetic.Research.Step4Compression.S34Slack
