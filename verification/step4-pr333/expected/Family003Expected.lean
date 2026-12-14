import Zeta23Arithmetic.New.Data.Different
import Zeta23.Step4Compression.Weighted.S1.Targets

/-!
Supplemental explicit statements for the Family 003 replay. These definitions
are authored separately from the composed proof and do not import a candidate
selector, a candidate population proof, or SevenEighthsNonvanishing.

The nonvanishing statement is the comparator interface published by openai/math
at 231fff3d84657fd4e36282e32c099d048bbe6b68. Its principal-character exception
is retained. The other four statements are the arithmetic interfaces in the
9 December GWIN assignment, using the existing Parameters and primeError.
This new fixture supplements, and does not change, the frozen GWIN.01–07 types.
It does not confer proof authority or independent review on a replay.
-/

noncomputable section
open Filter
open scoped DirichletCharacter
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Weighted.S1

namespace Step4Family003Expected

def Nonvanishing : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) →
      _root_.DirichletCharacter.LFunction χ s ≠ 0

def LinearSelector : Prop :=
  ∀ P : Parameters, ∀ᶠ T : ℝ in atTop,
    24 * T ∈ Set.Icc T (T ^ 2) ∧ ∀ A ∈ Set.Icc 0 (Real.exp T),
      |primeError P.d P.N₀ (Real.exp (24 * T)) -
        A * primeError P.d 1 (Real.exp (24 * T))| ≤ Real.exp (-T)

def QuadraticSelector : Prop :=
  ∀ P : Parameters, ∀ᶠ T : ℝ in atTop, ∀ A ∈ Set.Icc 0 (Real.exp T),
    |primeError P.d P.N₀ (Real.exp (T ^ 2)) -
      A * primeError P.d 1 (Real.exp (T ^ 2))| ≤ Real.exp (-T)

def ClosedPopulations : Prop :=
  (∀ κ : ℝ, 9 / 8 ≤ κ → CountRich {d | Good κ d}) ∧
  (∀ β T : ℝ, 7 / 8 < β → β < 1 → 0 ≤ T → ∃ d : Nat.Primes,
    AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1))

def RestrictedPopulations : Prop :=
  (∀ κ : ℝ, 19 / 16 ≤ κ → CountRich {d | Good κ d}) ∧
  (∀ β T : ℝ, 43 / 48 < β → β < 1 → 0 ≤ T → ∃ d : Nat.Primes,
    AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (β - 1))

end Step4Family003Expected
