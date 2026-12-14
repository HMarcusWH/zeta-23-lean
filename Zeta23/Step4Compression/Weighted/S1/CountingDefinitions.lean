import Zeta23.Step4Compression.Weighted.S1.Targets

namespace Zeta23.Step4Compression.Weighted.S1
noncomputable section

def MassWeight (G : Set Nat.Primes) (d : Nat.Primes) : ℝ := by
  classical
  exact if d ∈ G then Real.log (d.1 : ℝ) / d.1 else 0

def MassInf (G : Set Nat.Primes) : Prop := ¬ Summable (MassWeight G)

end
end Zeta23.Step4Compression.Weighted.S1
