import Zeta23.Step4Compression.Native.S5.Targets

noncomputable section
open Real Set Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace Zeta23.Step4Compression.Native.S5

def greenSampling (j : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Nat.floor z), log (k:ℝ)/sqrt (k:ℝ)*green j (log z-log k)

/-- Full positive-branch sampling estimate, to be proved from the
real-endpoint Euler–Maclaurin derivative and tail obligations. -/
def GreenSamplingEM (j : ℕ) : Prop :=
  ∃ (B : ℝ→ℝ) (C : ℝ), background j B ∧ 0 ≤ C ∧
    ∀ z ≥ 1, |greenSampling j z-B (log z)| ≤ C*(1+log z)*z^(1/2-2*(j:ℝ))

def smallFull (j : ℕ) (α X t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (cutoff α X),
    (ArithmeticFunction.moebius m:ℝ)/sqrt (m:ℝ)*greenSampling j (exp t/m)

def smallEarlier (j : ℕ) (α X t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (cutoff α X),
    ∑ k ∈ Finset.Icc 1 (Nat.floor (firstScale X)/m),
      (ArithmeticFunction.moebius m:ℝ)*log (k:ℝ)/
        sqrt ((m*k:ℕ):ℝ)*green j (t-log ((m*k:ℕ):ℝ))

end Zeta23.Step4Compression.Native.S5
