import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34LocalLettersDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34WordAssemblyDefs

/-! The archived M34 alphabet, weights and local evaluations on the literal finite places.
The local alphabet retains the credited Alpöge, Claude and Anthropic construction. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued WithZero WeilData Gf

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]

abbrev M34GlobalLetter := Σ w : FinPlace E, M34LocalLetter (n:=n) w

def m34GlobalWeight (r : ℕ) (a : M34GlobalLetter (E:=E) (n:=n)) : ℝ :=
    ((a.1.q:ℝ)^(r+r/2))⁻¹

def m34EvalAt (w : FinPlace E) (word : List (M34GlobalLetter (E:=E) (n:=n))) : GL n (LocField w) :=
  ((m34Decode w word).map (m34LocalStep w)).prod

end Zeta23Arithmetic.Research.Step4Compression.Continuation
