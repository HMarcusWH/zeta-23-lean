import Step4PR333Expected.SamplingJetExpected
import Zeta23.Step4Compression.Native.S5.RealEndpointEM

noncomputable section
open Real Set Filter MeasureTheory Polynomial
open scoped BigOperators Topology
namespace Step4PR333Expected.SamplingTail
open Zeta23.Step4Compression.Native.S5

def weightedJet (A B : Polynomial ℚ) (n : ℕ) (z u : ℝ) : ℝ :=
  normalizedBernoulli n u * iteratedDeriv n (SamplingJet.f A B z) u

/-- All logarithmic shifts are treated uniformly, and the same
positive-branch polynomial witnesses are used throughout. -/
def Backgrounds : Prop :=
  ∀ (j : ℕ) (A B : Polynomial ℚ), 1≤j →
    A.natDegree≤j-1 → B.natDegree≤j-1 →
    ∃ (I L R : ℝ→ℝ), background j I ∧ background j L ∧ background j R ∧
      ∀ z≥1,
        I (log z)=(∫ u in (1:ℝ)..z, SamplingJet.f A B z u) ∧
        L (log z)=SamplingJet.f A B z 1 -
          (∑ k ∈ Finset.Icc 1 (2*j),(-1:ℝ)^k *
            normalizedBernoulli k 1 * iteratedDeriv (k-1) (SamplingJet.f A B z) 1) ∧
        IntegrableOn (weightedJet A B (2*j) z) (Ioi 1) ∧
        R (log z)=(∫ u in Ioi (1:ℝ),weightedJet A B (2*j) z u)

def Tail : Prop :=
  ∀ (j : ℕ) (A B : Polynomial ℚ), 1≤j →
    A.natDegree≤j-1 → B.natDegree≤j-1 →
    (∀ z≥1, |iteratedDeriv (2*j-1) (SamplingJet.f A B z) z|≤
      (1+log z)*z^(1/2-2*(j:ℝ))) →
    ∃ C : ℝ, 0≤C ∧ ∀ z≥1,
      IntegrableOn (weightedJet A B (2*j) z) (Ioi z) ∧
      |normalizedBernoulli (2*j) z*iteratedDeriv (2*j-1) (SamplingJet.f A B z) z|+
        (∫ u in Ioi z,|weightedJet A B (2*j) z u|)≤
          C*(1+log z)*z^(1/2-2*(j:ℝ))

def EM : Prop :=
  ∀ j : ℕ,1≤j →
    ∃ p q : Polynomial ℝ, p.natDegree≤j+1 ∧ q.natDegree≤j+1 ∧
      ∃ C : ℝ,0≤C ∧ ∀ z≥1,
        |greenSampling j z-(exp (log z/2)*p.eval (log z)+
          exp (-log z/2)*q.eval (log z))|≤C*(1+log z)*z^(1/2-2*(j:ℝ))

end Step4PR333Expected.SamplingTail
