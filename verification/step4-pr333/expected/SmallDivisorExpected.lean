import Zeta23.Step4Compression.Native.S5.SamplingDefinitions

noncomputable section
open Real Set Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace Step4PR333Expected.SmallDivisor
open Zeta23.Step4Compression.Native.S5

def ExactSplit : Prop :=
  ∀ (j : ℕ) (α X t : ℝ), 0<α → α<1 → admissibleX X →
    t∈Icc (log (firstScale X)) (log X) →
      localRamp j X t=longMobius j α X t+smallFull j α X t-smallEarlier j α X t

def EarlierBackground : Prop :=
  ∀ (j : ℕ) (α X : ℝ), 1≤j → ∃ B : ℝ→ℝ, background j B ∧
    ∀ t≥log (firstScale X), 0<firstScale X → smallEarlier j α X t=B t

def ConditionalSmallBound : Prop :=
  ∀ (j : ℕ), 1≤j → GreenSamplingEM j →
    ∃ C : ℝ, 0≤C ∧ ∀ (α X : ℝ), 0<α → α<1 → admissibleX X →
      ∃ B : ℝ→ℝ, background j B ∧
        ∀ t∈Icc (log (firstScale X)) (log X),
          |localRamp j X t-longMobius j α X t-B t|≤
            C*(1+log X)*(cutoff α X:ℝ)^(2*j)*firstScale X^(1/2-2*(j:ℝ))

end Step4PR333Expected.SmallDivisor
