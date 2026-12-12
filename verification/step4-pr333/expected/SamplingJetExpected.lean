import Zeta23.Step4Compression.Native.S5.SamplingDefinitions
import Zeta23.Step4Compression.Native.S5.GreenJets

noncomputable section
open Real Set Polynomial
namespace Step4PR333Expected.SamplingJet
open Zeta23.Step4Compression.Native.S5

/-- Literal smooth extension of the positive Green branch. -/
def f (A B : Polynomial ℚ) (z u : ℝ) : ℝ :=
  log u / sqrt u *
    (exp ((log z-log u)/2)*(A.map (algebraMap ℚ ℝ)).eval (log z-log u) +
     exp (-(log z-log u)/2)*(B.map (algebraMap ℚ ℝ)).eval (log z-log u))

def Endpoint : Prop :=
  ∀ j : ℕ, 1≤j →
    ∃ A B : Polynomial ℚ, A.natDegree≤j-1 ∧ B.natDegree≤j-1 ∧
      (∀ s≥0, green j s=
        exp (s/2)*(A.map (algebraMap ℚ ℝ)).eval s+
        exp (-s/2)*(B.map (algebraMap ℚ ℝ)).eval s) ∧
      ∀ z≥1, ContDiffOn ℝ ⊤ (f A B z) (Ioi 0) ∧
        (∀ k : ℕ, k≤2*j-2 → iteratedDeriv k (f A B z) z=0) ∧
        iteratedDeriv (2*j-1) (f A B z) z = -log z*z^(1/2-2*(j:ℝ)) ∧
        |iteratedDeriv (2*j-1) (f A B z) z|≤(1+log z)*z^(1/2-2*(j:ℝ))

/-- Uniform in the logarithmic shift v and all positive u, with
polynomials fixed before the horizon. -/
def PolynomialRepresentation : Prop :=
  ∀ (A B : Polynomial ℚ) (n : ℕ),
    ∃ p q r s : Polynomial ℚ,
      p.natDegree≤A.natDegree ∧ q.natDegree≤A.natDegree ∧
      r.natDegree≤B.natDegree ∧ s.natDegree≤B.natDegree ∧
      ∀ (z u : ℝ), 0<z → 0<u →
        iteratedDeriv n (f A B z) u =
          u^(-(n:ℝ)-1/2) *
          (log u * (exp ((log z-log u)/2)*ratEval p (log z-log u)+
            exp (-(log z-log u)/2)*ratEval r (log z-log u))+
            (exp ((log z-log u)/2)*ratEval q (log z-log u)+
             exp (-(log z-log u)/2)*ratEval s (log z-log u)))

end Step4PR333Expected.SamplingJet
