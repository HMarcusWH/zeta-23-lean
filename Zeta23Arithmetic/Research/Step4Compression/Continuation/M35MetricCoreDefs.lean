import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33TriangleOrderedDefs

/-! M35: phase-safe ordered product estimates; no self-adjointness of the
individual normalized factors, no inverse factors, and no spectral theorem.
Uncompiled candidate; the ordered product is the literal M33 recurrence. -/
noncomputable section
open Module
open scoped InnerProductSpace
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The matching scalar product, in exactly the same recursion as M33. -/
def m35OrderedScalar (c : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | n+1, i => c i * m35OrderedScalar c n (i+1)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
