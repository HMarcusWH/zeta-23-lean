import Zeta23Arithmetic.Research.Step4Compression.Continuation.FixedPrimeBalancedSelector

/-! Expanded actual-function expectations, authored before the candidate.
All equivalences have explicit binders; no arrow/equivalence ambiguity.
Neither the old eighth-power tail nor a candidate-local target alias appears. -/
noncomputable section
open Real Set Filter
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace S34SlackR3FollowupExpected

def ActualLowerTailReceiver : Prop :=
  ∀ (s α : ℝ) (d : Nat.Primes) (_hs : 0 < s) (_hα : 0 ≤ α)
    (_hmargin : 1 / 2 - s ≤ (10 ^ 6 : ℝ) * α)
    (_tail : ∃ D : ℝ, 0 < D ∧ ∀ᶠ y : ℝ in atTop,
      -primeError (d : ℕ) 18480 y ≤ D * y ^ (-α))
    (_windows : AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
        ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)),
          primeError (d : ℕ) 18480 x ≤ C * x ^ (-1 / 2 + s)),
    AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
      ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)), 0 < s ∧ 0 < C ∧ 2 ≤ x ∧
        ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
          ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
            u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
            primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
              A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)

def ActualFiveFortyEighthsReceiver : Prop :=
  ∀ (s : ℝ) (d : Nat.Primes) (_hs : 0 < s)
    (_tail : ∃ D : ℝ, 0 < D ∧ ∀ᶠ y : ℝ in atTop,
      |primeError (d : ℕ) 18480 y| ≤ D * y ^ (-(5 / 48 : ℝ)))
    (_windows : AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
        ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)),
          primeError (d : ℕ) 18480 x ≤ C * x ^ (-1 / 2 + s)),
    AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
      ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)), 0 < s ∧ 0 < C ∧ 2 ≤ x ∧
        ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
          ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
            u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
            primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
              A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)

def ActualSevenEighthsEquivalence : Prop :=
  ∀ (_hNV : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ},
      (7 / 8 : ℝ) < z.re → ¬ (χ = 1 ∧ z = 1) → χ.LFunction z ≠ 0)
    (s : ℝ) (d : Nat.Primes) (_hs : 0 < s),
    (AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
      ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)), 0 < s ∧ 0 < C ∧ 2 ≤ x ∧
        ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
          ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
            u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
            primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
              A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)) ↔
    (AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
      ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)),
        primeError (d : ℕ) 18480 x ≤ C * x ^ (-1 / 2 + s))

def ActualSevenEighthsPopulation : Prop :=
  ∀ (_hNV : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ},
      (7 / 8 : ℝ) < z.re → ¬ (χ = 1 ∧ z = 1) → χ.LFunction z ≠ 0),
    (∀ s : ℝ, 0 < s → CountRich {d : Nat.Primes | AllowedPrime d ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
        ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)), 0 < s ∧ 0 < C ∧ 2 ≤ x ∧
          ∃ A : ℝ, 0 ≤ A ∧ A ≤ Real.exp ((10 ^ 6 : ℝ) * Real.log x) ∧
            ∀ u : ℝ, (10 ^ 6 : ℝ) * Real.log x ≤ u →
              u ≤ ((10 ^ 6 : ℝ) * Real.log x) ^ 2 →
              primeError (d : ℕ) 18480 x - primeError (d : ℕ) 18480 (Real.exp u) +
                A * primeError (d : ℕ) 1 (Real.exp u) ≤ C * x ^ (-1 / 2 + s)}) ↔
    (∀ s : ℝ, 0 < s → CountRich {d : Nat.Primes | AllowedPrime d ∧
      ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
        ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)),
          primeError (d : ℕ) 18480 x ≤ C * x ^ (-1 / 2 + s)})

end S34SlackR3FollowupExpected
