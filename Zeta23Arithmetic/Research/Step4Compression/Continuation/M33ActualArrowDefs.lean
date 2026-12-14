import Zeta23Arithmetic.New.Exchange.ChainNorms

/-! Shared definitions for the archived M33 actual receivers. Retained
source constructions are attributed to Levent Alpöge, Claude and Anthropic,
Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207. -/
noncomputable section
open Fintype Gf NumberField Matrix Space WeilData

namespace Data

variable {P} (D : Data P)

/-- The coset type of the actual false triangle at trivial twist. -/
abbrev m33ArrowCoset := Gf D.E (D.GridIndex false 0 0) ⧸
    localLevel (D.GridIndex false 0 0)
      (D.triangleModulus false (1:D.MFoldTwist)).places.conjClosureᶜ

abbrev m33ArrowIdentity : D.m33ArrowCoset :=
  ((1:Gf D.E (D.GridIndex false 0 0)) : D.m33ArrowCoset)

/-- The precise coefficient of the actual Rallis sum, with target rank 6r. -/
def m33ArrowVacuum (i : ℕ) (γ : D.m33ArrowCoset) : ℂ :=
  vacuumCoeff (card (D.GridIndex false 0 1))
    (D.gridChar (1:D.MFoldTwist) true i (D.GridIndex false 0 1)) (cosetRep γ).1

end Data
