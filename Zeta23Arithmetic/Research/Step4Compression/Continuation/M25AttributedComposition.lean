/-
ATTRIBUTED RECONSTRUCTION BASELINE ONLY. M24 short normalization and M22
period-generator construction adapt original Alpöge / Claude / Anthropic
bodies, upstream lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. These compositions are uncompiled. A strict dependency cut
cannot import this module until its actual allowed dependencies have been
independently reviewed. No terminal theorem, independence claim or registry
promotion is made here.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M25AggregateComposition
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M24AttributedShortComposition
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M22AttributedGeneratorRefactor

noncomputable section
open Real Module Parameters
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Candidate actual common-family receipt. No new explicit supplier
hypothesis remains at this interface, but all uncompiled source candidates
and the attributed arithmetic reconstruction remain dependencies. -/
theorem m25_attributed_common_candidate (P : Parameters) (D : Data P) :
    PaidStrongCompletion D := by
  obtain ⟨hd,hdc,hpre⟩ := D.m24_literal_preimage_candidate
  have hb : 1000≤D.b := D.le_of_hasLogBound
  have hb4 : (10:ℝ)≤D.b^4 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 4
    norm_num at h
    linarith
  have h5 : 5*(D.b^4)⁻¹≤(1/2:ℝ) := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h := mul_le_mul_of_nonneg_right
    (show (1/2:ℝ)≤1-5*(D.b^4)⁻¹ by linarith)
    (show 0≤(finrank ℂ D.Column:ℝ) by positivity)
  have hc : (finrank ℂ D.Column:ℝ)≤2*D.rowDim := by linarith only [h,hdc]
  exact m25_strong_completion_of_short P D hd hc
    D.m24_strong_short_attributed_candidate (m22_period_generators_attributed_refactor D)

/-- Exact three supplier proposition types, candidate composition only.
This root is segregated with both attributed normalization modules. -/
theorem m25_attributed_suppliers_candidate :
    FullQuotientSupplier ∧ FullAggregateSupplier ∧ FullDefectSupplier :=
  m25_suppliers_of_common m25_attributed_common_candidate

/-- The stronger remainder estimate, not a prime-error or RH terminal. -/
theorem m25_attributed_star_twelve_candidate (P : Parameters) (D : Data P) :
    D.m*D.remainder≤12*(D.logB*D.budget) :=
  m25_star_twelve_of_common P D (m25_attributed_common_candidate P D)

/-- Exact original short/long covolume supply at the attributed baseline.
Separate from the selected-family aggregate route. No new positivity
premise is added to either exact old theorem type. -/
theorem m25_attributed_exact_covolume_candidate : ExactCovolumeSupplier := by
  intro P D
  exact ⟨D.m24_literal_preimage_candidate.1,D.m24_exact_short_attributed_candidate,
    m25_exact_long_of_period_generators P D (m22_period_generators_attributed_refactor D)⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
