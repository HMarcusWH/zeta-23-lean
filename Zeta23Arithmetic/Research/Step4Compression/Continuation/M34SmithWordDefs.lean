import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34LocalLettersDefs

/-! M34 local Smith-to-word bridge, using the retained Smith normal form
and diagonal minuscule lemma (Alpöge / Claude / Anthropic, Apache-2.0,
upstream lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207).
All bodies require elaboration at the pinned toolchain. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued WithZero
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)

/-- Elementary diagonal atom: one uniformizer in one coordinate. -/
def m34DiagAtom (j : n) : GL n (LocField w) :=
  diagGL (fun i => if i=j then uniformizer w else 1)

/-- A signed list of |a| elementary factors for a single coordinate. -/
def m34AtomWord (j : n) : ℤ → List (Bool × GL n (LocField w))
  | .ofNat k => List.replicate k (true,m34DiagAtom w j)
  | .negSucc k => List.replicate (k+1) (false,(m34DiagAtom w j)⁻¹)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
