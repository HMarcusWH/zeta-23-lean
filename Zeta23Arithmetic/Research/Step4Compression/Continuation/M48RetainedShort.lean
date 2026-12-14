import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ActualPrefix

/-! RETAINED SOURCE branch. The allowed S3.12 construction explicitly
uses Data.short_forms, not its old enough-forms or final family theorem.
This branch is NOT eligible for a strict cut excluding old short proofs.
Retained donor: Alpöge / Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0. Uncompiled. -/
noncomputable section
open Parameters
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

theorem m48_retained_normalization_candidate {P} (D : Data P) : Nonempty (M48Normalization D) :=
  m48_normalization_of_literal D D.short_forms

/-- Actual direct-enough S3.12 replacement candidate, old quantified type.
The registry-designated exact S3.12 target definition is absent at the pin. -/
theorem m48_retained_exact_short_from_m47_candidate {P} (D : Data P) : ExactShort D :=
  m48_exact_short_of_enough_normalization D (m48_retained_normalization_candidate D)
    D.m47_exact_enough_candidate

/-- Stronger single prefix for downstream arithmetic, with explicit tags. -/
theorem m48_retained_strong_prefix_candidate {P} (D : Data P) : Nonempty (M48StrongPrefix D) :=
  m48_strong_prefix_of_normalization D (m48_retained_normalization_candidate D)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
