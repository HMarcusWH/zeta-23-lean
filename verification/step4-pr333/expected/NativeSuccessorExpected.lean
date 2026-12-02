import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.ExceptionalZero.NontrivialZeroConversion
import Zeta23.OPICARound6.PrimeDeficit.Source
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology BigOperators
open Zeta23.OPICATerminal Zeta23.OPICARound6.PrimeDeficit
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Native.S5Prefix
namespace Step4PR333Expected.NativeSuccessor

def LongRate (j : ℕ) : Prop :=
  Tendsto (fun X => Real.log (1+longStandard j X)/Real.log X) atTop (𝓝 displacement)

def S507a : Prop :=
  ∀ j : ℕ, 1 ≤ j → LongRate j → S5Abs j → RiemannHypothesis

def S507b : Prop :=
  ∀ (j : ℕ) (θ : ℝ), 1 ≤ j → 0 ≤ θ → θ < 1 →
    LongRate j → S5Contract j θ → RiemannHypothesis

def S501a : Prop :=
  Continuous causalGreenOne ∧ Monotone causalGreenOne ∧
    (∀ s : ℝ, 0 ≤ causalGreenOne s) ∧ (∀ s < 0, causalGreenOne s = 0) ∧
    causalGreenOne 0 = 0 ∧
    HasDerivWithinAt causalGreenOne 1 (Ici 0) 0 ∧
    (∀ s > 0, deriv (deriv causalGreenOne) s = causalGreenOne s/4)

def S501f : Prop :=
  ∀ t : ℝ,
    exp (-t/2)*literalG (exp t) =
      (∑ n ∈ Finset.Icc 1 (Nat.floor (exp t)),
        ArithmeticFunction.vonMangoldt n / Real.sqrt (n:ℝ) *
          causalGreenOne (t-log n))+(1+Real.eulerMascheroniConstant-t)*exp (t/2)

def S502a : Prop :=
  ∀ C C' : ℝ, 1 < C' → C' < C →
    (∀ᶠ T : ℝ in atTop, let s0 := (1/4096:ℝ); let S := T-s0;
      0 < S ∧ ∀ t ∈ Icc (S-C'*log S) S,
        ∀ v ∈ Icc (-s0) s0, t+v ∈ Icc (T-C*log T) T) ∧
    Tendsto (fun T : ℝ => (T-(1/4096:ℝ))/T) atTop (𝓝 1)

def S503c : Prop :=
  ∀ (j : ℕ) (X : ℝ) (f : ℝ → ℝ),
    0 ≤ quotientL1 j X f ∧
    (∀ B : ℝ → ℝ, background j B →
      quotientL1 j X f ≤ ∫ t in Icc (log (firstScale X)) (log X), |f t-B t|) ∧
    ∀ ε > 0, ∃ B : ℝ → ℝ, background j B ∧
      (∫ t in Icc (log (firstScale X)) (log X), |f t-B t|) < quotientL1 j X f+ε

def S506c : Prop :=
  ∀ (j m k : ℕ) (X : ℝ), 1 ≤ j → admissibleX X →
    cutoff (standardAlpha j) X < m → ((m*k:ℕ):ℝ) ≤ X →
    (k:ℝ) ≤ X/((cutoff (standardAlpha j) X+1:ℕ):ℝ) ∧
    X/((cutoff (standardAlpha j) X+1:ℕ):ℝ) ≤
      X^(standardAlpha j)*(log X)^(2*(1-standardAlpha j))

def PrefixMaxStandardConfinement : Prop :=
  ∀ (θ : ℝ), 0 ≤ θ → θ < 1 →
    (∀ J : ℕ, ∃ j : ℕ, max 1 J ≤ j ∧
      displacement ≤ θ*displacement+1/(8*(j:ℝ))) → RiemannHypothesis

end Step4PR333Expected.NativeSuccessor
