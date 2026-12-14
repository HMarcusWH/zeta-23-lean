import Zeta23Arithmetic.Lib.General.LinearAlgebra.ColumnLattices
import Zeta23Arithmetic.Lib.Weil.Unramified.HeckeGL

/-! M34 local alphabet on the actual local GL quotient. Uses the retained
HeckeGL minuscule classification (Levent Alpöge / Claude / Anthropic,
Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207).
No general DVR neighbor-classification theorem is assumed. Uncompiled. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)

abbrev M34LocalLetter := Bool × (n → ResField w)

-- Retained adelic finiteness supplies the concrete cardinality enumeration.
def m34ResidueFintype : Fintype (ResField w) := Fintype.ofFinite _

/-- True: index-q descent. False: index-q ascent. Zero vector is a dummy
letter, included in the counting bound; no nonzero generator is omitted. -/
def m34LocalStep (a : M34LocalLetter (n:=n) w) : GL n (LocField w) :=
  if a.2 = 0 then 1 else
    if a.1 then transposeGL (basicCosetRep (Submodule.span (ResField w) {a.2}))
    else (basicCosetRep (Submodule.span (ResField w) {a.2}))⁻¹

def m34SignedStep (b : Bool) (g : GL n (LocField w)) : Prop :=
  if b then g ∈ basicDoubleCoset n w 1 else g⁻¹ ∈ basicDoubleCoset n w 1

end Zeta23Arithmetic.Research.Step4Compression.Continuation
