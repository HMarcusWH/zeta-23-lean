import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData

/-!
Common-period and common-fit data for literal-prefix quotient completion.

This structure retains an actual M49FixedCompletion and identifies its
period and fitted family with externally fixed choices. It introduces
no proof of a relative span, short normalization, quotient supplier or
terminal statement.

The underlying M49 arithmetic retains its original attribution to
Alpöge / Claude / Anthropic,
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0.

Source candidate against PR #333 head
35de178dbbca5700ec884f368ec7849075a296fe. Qualification is separate.
-/

noncomputable section
open Real Parameters
open LevelPlaces.LevelForm

namespace Zeta23Arithmetic.Research.Step4Compression.S4Q
open Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- A source completion retaining the common period and fitted family as
indices. Its rows, generators, index-loss sequence and uniform prefix
covolume are the fields of the actual M49 receipt. -/
structure CommonPrefixQuotientReceipt {P : Parameters} (D : Data P)
    (c : D.MFoldTwist → ℂˣ) (θ : PrimePadicIso → D.MFoldTwist)
    (n : ℕ) (y : Fin n → D.rows) (V δ : ℝ) where
  completion : M49FixedCompletion D n y V δ
  period_eq : completion.period = c
  fit_eq : completion.θ = θ

end Zeta23Arithmetic.Research.Step4Compression.S4Q
