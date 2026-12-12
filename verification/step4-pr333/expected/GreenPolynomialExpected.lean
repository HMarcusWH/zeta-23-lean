import Zeta23.Step4Compression.Native.S5.Targets

noncomputable section
open Real Polynomial
open Zeta23.Step4Compression.Native.S5
namespace Step4PR333Expected.GreenPolynomial

def S501c : Prop :=
  ∀ (j : ℕ), 1≤j → ∃ A B : Polynomial ℚ,
    A.natDegree≤j-1 ∧ B.natDegree≤j-1 ∧
    ∀ s≥0, green j s=
      exp (s/2)*(A.map (algebraMap ℚ ℝ)).eval s+
      exp (-s/2)*(B.map (algebraMap ℚ ℝ)).eval s

end Step4PR333Expected.GreenPolynomial
