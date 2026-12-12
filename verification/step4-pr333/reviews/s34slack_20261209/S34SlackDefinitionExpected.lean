import Zeta23Arithmetic.Research.Step4Compression.S34Slack.Targets

/-!
Proposed independently authored literal statement-source fixture for S34S.04,
derived from the attached 9 December assignment and frozen registry statement.
It is a new review artifact, not a mutation of an existing frozen fixture.
The original target bodies are deliberately not used to define these RHSs.
No assertion of Lean qualification or scientific admission is made here.
-/

noncomputable section
open Zeta23.Step4Compression.Common Zeta23.OPICATerminal.Weighted

namespace Step4PR333Expected.S34SlackLiteral

def BalancedResidual (d : Nat.Primes) (M : ℕ) [NeZero M]
    (s C x : ℝ) : Prop :=
  0 < s ∧ 0 < C ∧ 2 ≤ x ∧
    ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
      ∀ u : ℝ,
        (10 ^ 6 : ℝ) * Real.log x ≤ u →
        u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
        primeError (d : ℕ) M x - primeError (d : ℕ) M (Real.exp u) +
          A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)

def BalancedGood (s : ℝ) (d : Nat.Primes) : Prop :=
  AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧
    ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
      ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
        0 < s ∧ 0 < C ∧ 2 ≤ x ∧
          ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
            ∀ u : ℝ,
              (10 ^ 6 : ℝ) * Real.log x ≤ u →
              u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
              primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
                A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)

def BalancedSupplier : Prop :=
  ∀ s : ℝ, 0 < s → CountRich {d | BalancedGood s d}

end Step4PR333Expected.S34SlackLiteral
