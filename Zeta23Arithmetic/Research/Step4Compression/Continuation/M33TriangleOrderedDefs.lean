/-
Copyright 2026 Anthropic, PBC. Apache License, Version 2.0.
Adapted from Alpöge / Claude / Anthropic, lsernau/grh-lean,
commit 72fead102f663d5c7a407964a13dc0cf9d977207.
M33 changes the existential determinant witness into a literal ordered
operator product, retaining the square-law induction and attribution.
This is a source refactor/strengthening candidate, not an independent proof
of the retained triangle theorem. Uncompiled.
-/
import Zeta23Arithmetic.New.Exchange.TriangleNorms

noncomputable section
open ComplexInnerProductSpace Finset Module ComplexConjugate

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Order is fixed by the row offset, leftmost factor first. -/
def m33OrderedGram {U : Type*} [AddCommGroup U] [Module ℂ U]
    (S : ℕ → End ℂ U) : ℕ → ℕ → End ℂ U
  | 0, _ => 1
  | n+1, i => S i * m33OrderedGram S n (i+1)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
