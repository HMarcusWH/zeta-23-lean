import Mathlib

noncomputable section
namespace Zeta23.Step4Compression.Native.RoughSurvivor

/-- Literal roughness: every prime divisor is strictly above the cutoff.
Squarefree support is supplied by the actual Möbius coefficient. -/
def roughLabel (y n : ℕ) : Prop :=
  ∀ p : ℕ,p.Prime → p∣n → y<p

def roughMobius (y n : ℕ) : ℝ := by
  classical
  exact if roughLabel y n then (ArithmeticFunction.moebius n:ℝ) else 0

def smoothLabel (y n : ℕ) : Prop :=
  ∀ p : ℕ,p.Prime → p∣n → p≤y

def smoothIndicator (y n : ℕ) : ℝ := by
  classical
  exact if n=0 then 0 else if smoothLabel y n then 1 else 0

end Zeta23.Step4Compression.Native.RoughSurvivor
