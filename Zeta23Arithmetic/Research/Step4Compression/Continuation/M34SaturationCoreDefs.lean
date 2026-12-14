import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Units.Defs

/-! The definition-only integral diagonal pivot chosen in the M34 archive. -/
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {K : Type} [Field K] (O : Subring K)

/-- The saturating diagonal entry is 1 on integral pivots and d^-1 on
nonintegral pivots. This avoids quotients of infinite additive groups. -/
def m34SatUnit (d : Kˣ) : Kˣ := if d.1 ∈ O then 1 else d⁻¹

end Zeta23Arithmetic.Research.Step4Compression.Continuation
