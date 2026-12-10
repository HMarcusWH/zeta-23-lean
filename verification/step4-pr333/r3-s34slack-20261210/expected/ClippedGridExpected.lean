import Zeta23Arithmetic.Research.Step4Compression.Continuation.FixedPrimeBalancedSelector

/-! Independent literal expectations for the R3 actual prime-error mesh reduction.
Original version preceded the candidate. The three equivalence parentheses were
corrected after the source draft and before any compilation; this correction is
retrospective. The original bytes are preserved in evidence. No candidate module
is imported. -/
noncomputable section
open Real Set Filter
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Analytic.GWIN
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace S34SlackR3MeshExpected

def RightTransport : Prop :=
  ∀ (d M : ℕ) [Fact d.Prime] [NeZero M] (x z : ℝ), 0 < x → x ≤ z →
    primeError d M x ≤ primeError d M z +
      (Real.log z - Real.log x) / (Nat.totient M : ℝ)

def PowerMesh : Prop :=
  ∀ (d M : ℕ) [Fact d.Prime] [NeZero M] (s C D x z : ℝ),
    s ≤ 1 / 2 → 0 ≤ C → 0 < x → x ≤ z →
    z - x ≤ D * x ^ (1 / 2 + s) →
    primeError d M z ≤ C * z ^ (-1 / 2 + s) →
    primeError d M x ≤ (C + D / (Nat.totient M : ℝ)) * x ^ (-1 / 2 + s)

def WindowGridEquivalence : Prop :=
  ∀ (s : ℝ) (d : Nat.Primes), 0 < s → s ≤ 1 / 2 →
    ((AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ ∀ x ∈ Icc Y (Y ^ (3 / 2 : ℝ)),
        primeError (d : ℕ) 18480 x ≤ C * x ^ (-1 / 2 + s)) ↔
    (AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ ∀ j : ℕ,
        j ≤ Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s)) →
        primeError (d : ℕ) 18480
            (min (Y + (j : ℝ) * Y ^ (1 / 2 + s)) (Y ^ (3 / 2 : ℝ))) ≤
          C * (min (Y + (j : ℝ) * Y ^ (1 / 2 + s))
            (Y ^ (3 / 2 : ℝ))) ^ (-1 / 2 + s)))

def BalancedGridEquivalence : Prop :=
  ∀ (s : ℝ) (d : Nat.Primes), 0 < s → s ≤ 1 / 2 →
    EighthPowerTail (primeError (d : ℕ) 18480) →
    (balancedGood s d ↔
    (AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ ∀ j : ℕ,
        j ≤ Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s)) →
        primeError (d : ℕ) 18480
            (min (Y + (j : ℝ) * Y ^ (1 / 2 + s)) (Y ^ (3 / 2 : ℝ))) ≤
          C * (min (Y + (j : ℝ) * Y ^ (1 / 2 + s))
            (Y ^ (3 / 2 : ℝ))) ^ (-1 / 2 + s)))

def SmallGridSupplier : Prop :=
  (∀ d : Nat.Primes, AllowedPrime d → EighthPowerTail (primeError (d : ℕ) 18480)) →
    (independent_slack_or_balanced_supplier_balanced_windows_target ↔
    ∀ s : ℝ, 0 < s → s < 3 / 8 →
      CountRich {d : Nat.Primes | AllowedPrime d ∧
        ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧
          ∀ j : ℕ,
            j ≤ Nat.ceil ((Y ^ (3 / 2 : ℝ) - Y) / Y ^ (1 / 2 + s)) →
            primeError (d : ℕ) 18480
                (min (Y + (j : ℝ) * Y ^ (1 / 2 + s)) (Y ^ (3 / 2 : ℝ))) ≤
              C * (min (Y + (j : ℝ) * Y ^ (1 / 2 + s))
                (Y ^ (3 / 2 : ℝ))) ^ (-1 / 2 + s)})

end S34SlackR3MeshExpected
