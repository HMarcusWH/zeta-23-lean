import Zeta23.Step4Compression.Native.S5.SamplingDefinitions
import Mathlib.Data.Nat.Find

noncomputable section
open Real Set Filter
namespace Zeta23.Step4Compression.Native.S5

/-- Only compact source, polynomial Green and Euler--Maclaurin losses.
The common displacement-envelope constant is paid separately. -/
def sourceSlowPrice (M C : ℕ → ℝ) (j : ℕ) (T : ℝ) : ℝ :=
  (M j)^2*(3/2)*T + (2:ℝ)^j*T^(j+1) + 4*C j*T^2

/-- A paid order must work for every later horizon, not just at a single
fortunate horizon. This predicate does not refer to zeros or displacement. -/
def sourceOrderPaid (M C : ℕ → ℝ) (j : ℕ) (T : ℝ) : Prop :=
  1≤j ∧ ∀ t≥T,1≤t ∧ log (1+sourceSlowPrice M C j t)/t≤1/(j:ℝ)

def sourceSlowOrder (M C : ℕ → ℝ) (T : ℝ) : ℕ := by
  classical
  exact max 1 (Nat.findGreatest (fun j=>sourceOrderPaid M C j T) (Nat.floor T))

end Zeta23.Step4Compression.Native.S5
