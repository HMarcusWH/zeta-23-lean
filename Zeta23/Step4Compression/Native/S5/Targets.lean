import Zeta23.Step4Compression.Common.Definitions
import Zeta23.OPICATerminal.DisplacementCore

/-! Exact finite local histories and open native supplier propositions.
Definitions alone do not prove source identities, existence of the rate,
or any cancellation. The j=0 totalization is excluded by every target. -/
namespace Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Common Zeta23.OPICATerminal
open MeasureTheory Set
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

noncomputable section

def green : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => causalGreenOne
  | j + 2 => fun s =>
    if 0 ≤ s then ∫ t in (0 : ℝ)..s, causalGreenOne (s - t) * green (j + 1) t
    else 0

def firstScale (X : ℝ) : ℝ := X / (Real.log X)^2

def standardAlpha (j : ℕ) : ℝ := 1 / (4 * (j : ℝ))

def cutoff (α X : ℝ) : ℕ := Nat.floor ((firstScale X) ^ (1 - α))

def admissibleX (X : ℝ) : Prop := Real.exp 4 ≤ X ∧ 2 ≤ firstScale X

def background (j : ℕ) (B : ℝ → ℝ) : Prop :=
  ∃ p q : Polynomial ℝ, p.natDegree ≤ j + 1 ∧ q.natDegree ≤ j + 1 ∧
    ∀ t, B t = Real.exp (t / 2) * p.eval t + Real.exp (-t / 2) * q.eval t

def localRamp (j : ℕ) (X t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor (Real.exp t)),
    if firstScale X < (n : ℝ) then
      ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * green j (t - Real.log n)
    else 0

def longMobius (j : ℕ) (α X t : ℝ) : ℝ :=
  let N := Nat.floor (Real.exp t)
  ∑ m ∈ Finset.Icc (cutoff α X + 1) N,
    ∑ k ∈ Finset.Icc 1 (N / m),
      if firstScale X < ((m * k : ℕ) : ℝ) then
        (ArithmeticFunction.moebius m : ℝ) * Real.log (k : ℝ) /
          Real.sqrt ((m * k : ℕ) : ℝ) * green j (t - Real.log ((m * k : ℕ) : ℝ))
      else 0

def quotientL1 (j : ℕ) (X : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ B : ℝ → ℝ, background j B ∧
    r = ∫ t in Icc (Real.log (firstScale X)) (Real.log X), |f t - B t|}

def localQuotient (j : ℕ) (X : ℝ) : ℝ := quotientL1 j X (localRamp j X)

def longQuotient (j : ℕ) (α X : ℝ) : ℝ := quotientL1 j X (longMobius j α X)

def longStandard (j : ℕ) (X : ℝ) : ℝ := longQuotient j (standardAlpha j) X

def S5Abs (j : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ X : ℝ, B ≤ X ∧ admissibleX X ∧
    longStandard j X ≤ X ^ ε

def S5Contract (j : ℕ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ X : ℝ, B ≤ X ∧ admissibleX X ∧
    Real.log (1 + longStandard j X) / Real.log X ≤ θ * displacement + ε

def long_mobius_abs_supplier_independent_target : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ S5Abs j

def long_mobius_contraction_supplier_independent_target : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ S5Contract j θ

end
end Zeta23.Step4Compression.Native.S5
