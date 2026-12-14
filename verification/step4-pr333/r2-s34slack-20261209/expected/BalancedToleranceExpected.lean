import Zeta23Arithmetic.Research.Step4Compression.S34Slack.Targets

/-! Independent literal expectations for the R2-05 tolerance extension.
Authored before the candidate proof file. These definitions never refer to
the proposed theorem names or a proposed reduced-supplier alias. -/
namespace S34SlackR2Expected
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
noncomputable section

def ResidualMonotone : Prop :=
  ∀ (d : Nat.Primes) (M : ℕ) [NeZero M] (s t C x : ℝ), s ≤ t →
    (0 < s ∧ 0 < C ∧ 2 ≤ x ∧
      ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
        ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
          u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
          primeError (d : ℕ) M x - primeError (d : ℕ) M (Real.exp u) +
            A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)) →
    (0 < t ∧ 0 < C ∧ 2 ≤ x ∧
      ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
        ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
          u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
          primeError (d : ℕ) M x - primeError (d : ℕ) M (Real.exp u) +
            A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + t))

def GoodMonotone : Prop :=
  ∀ (s t : ℝ) (d : Nat.Primes), s ≤ t →
    (AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
        0 < s ∧ 0 < C ∧ 2 ≤ x ∧
        ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
          ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
            u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
            primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
              A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)) →
    (AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
        0 < t ∧ 0 < C ∧ 2 ≤ x ∧
        ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
          ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
            u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
            primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
              A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + t))

def PopulationMonotone : Prop :=
  ∀ (s t : ℝ), s ≤ t →
    CountRich {d : Nat.Primes |
      AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
        max B 2 ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
          0 < s ∧ 0 < C ∧ 2 ≤ x ∧
          ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
            ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
              u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
              primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
                A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)} →
    CountRich {d : Nat.Primes |
      AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
        max B 2 ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
          0 < t ∧ 0 < C ∧ 2 ≤ x ∧
          ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
            ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
              u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
              primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
                A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + t)}

def FullSmallEquivalence : Prop :=
  (∀ s : ℝ, 0 < s → CountRich {d : Nat.Primes |
    AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
        0 < s ∧ 0 < C ∧ 2 ≤ x ∧
        ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
          ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
            u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
            primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
              A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)}) ↔
  (∀ s : ℝ, 0 < s → s < 3 / 8 → CountRich {d : Nat.Primes |
    AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)),
        0 < s ∧ 0 < C ∧ 2 ≤ x ∧
        ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
          ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
            u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
            primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
              A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)})

end
end S34SlackR2Expected
