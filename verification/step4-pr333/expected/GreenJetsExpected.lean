import Zeta23.Step4Compression.Native.S5.Targets

noncomputable section
open Real Polynomial
open Zeta23.Step4Compression.Native.S5
namespace Step4PR333Expected.GreenJets

def S501d : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ A B : Polynomial ℚ,
    A.natDegree ≤ j-1 ∧ B.natDegree ≤ j-1 ∧
    let f : ℝ→ℝ := fun s=>exp (s/2)*(A.map (algebraMap ℚ ℝ)).eval s+
      exp (-s/2)*(B.map (algebraMap ℚ ℝ)).eval s
    (∀ s ≥ 0,green j s=f s) ∧
    (∀ k : ℕ,k ≤ 2*j-2 → iteratedDeriv k f 0=0) ∧
    iteratedDeriv (2*j-1) f 0=1

end Step4PR333Expected.GreenJets
