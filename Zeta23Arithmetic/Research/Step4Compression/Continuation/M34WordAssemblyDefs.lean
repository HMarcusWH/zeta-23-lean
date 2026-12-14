import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33M34WalkWordsDefs

/-! Definition-only local word decoder from the M34 archive. -/
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Type*} {A : P → Type*} [DecidableEq P]

def m34Decode (p : P) : List (Sigma A) → List (A p)
  | [] => []
  | x::xs => if h : x.1=p then (h ▸ x.2)::m34Decode p xs else m34Decode p xs

end Zeta23Arithmetic.Research.Step4Compression.Continuation
