import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.OPICATerminal.DisplacementCore
import Mathlib.NumberTheory.BernoulliPolynomials

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
open Zeta23.Step4Compression.Native.S5 Zeta23.Step4Compression.Native.S5Prefix
namespace Step4PR333Expected.LongBridge

def S5P09Conditional : Prop :=
  ∀ (j : ℕ) (θ : ℝ), 1 ≤ j → 0 ≤ θ → θ<1 →
    Tendsto (fun X=>log (1+longStandard j X)/log X) atTop
      (𝓝 Zeta23.OPICATerminal.displacement) →
    quadContraction j θ → RiemannHypothesis

def LongRateConditional : Prop :=
  ∀ (j : ℕ) (E : ℝ→ℝ), 1 ≤ j →
    (∀ᶠ X in atTop,0 ≤ E X ∧ |localQuotient j X-longStandard j X| ≤ E X) →
    Tendsto (fun X=>log (1+E X)/log X) atTop (𝓝 0) →
    Tendsto (fun X=>log (1+longStandard j X)/log X) atTop
      (𝓝 Zeta23.OPICATerminal.displacement)

def normalizedBernoulli (k : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.bernoulli k).map (algebraMap ℚ ℝ)).eval (Int.fract x) /
    (k.factorial:ℝ)

def EndpointEM : Prop :=
  ∀ (m : ℕ) (z : ℝ) (F : ℕ→ℝ→ℝ), 1 ≤ m → 1 ≤ z →
    (∀ k ≤ m,ContinuousOn (F k) (Icc 1 z)) →
    (∀ k < m,∀ x∈Ioo 1 z,HasDerivAt (F k) (F (k+1) x) x) →
    (∑ k ∈ Finset.Icc 1 (Nat.floor z),F 0 k)=
      (∫ x in (1:ℝ)..z,F 0 x)+F 0 1+
      (∑ k ∈ Finset.Icc 1 m,(-1:ℝ)^k*
        (normalizedBernoulli k z*F (k-1) z-normalizedBernoulli k 1*F (k-1) 1))+
      (-1:ℝ)^(m+1)*(∫ x in (1:ℝ)..z,normalizedBernoulli m x*F m x)

end Step4PR333Expected.LongBridge
