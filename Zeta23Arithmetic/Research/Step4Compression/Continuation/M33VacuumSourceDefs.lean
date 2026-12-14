import Zeta23Arithmetic.Lib.SiegelWeil.RallisInner.SharpData
import Zeta23Arithmetic.Lib.Weil.Construction.FiniteMultiplier
import Zeta23Arithmetic.Lib.Adelic.Unitary.CongruenceLevel

/-! Shared definitions for the archived M33 actual receivers. Retained
source constructions are attributed to Levent Alpöge, Claude and Anthropic,
Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207. -/
noncomputable section
open Gf NumberField Matrix WeilData Space Subgroup GeneralLinearGroup

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]

/-- Encode a coset by its tuple of local GL/Kw cosets. This is an
injection, not a double-coset count. -/
def m33LocalCosetTuple (A : Set (FinPlace E)) (γ : Gf E n ⧸ localLevel n A) :
    ∀ w : FinPlace E, GL n (LocField w) ⧸ Kw n w :=
  fun w => ((cosetRep γ).1.atPlace w : GL n (LocField w) ⧸ Kw n w)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
