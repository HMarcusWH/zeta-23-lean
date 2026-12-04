import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! Exact M25 raw-main-height body, renamed only. Attributed source
Alpöge / Claude / Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. No new arithmetic estimate or proof qualification. -/

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm Data
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
/-- Only the main-height scale is needed. The prime sum estimate is the
retained arithmetic argument, stated before the old combined coarse
height/remainder theorem. Candidate scale elaboration remains pending. -/
theorem m49_raw_main_height_abs (P : Parameters) (D : Data P) :
    |D.mainHeight| ≤ D.b^3 := by
  have {σ y l} [h : D.HasLogUpper (D.a * (2 * y)) l] :
      D.HasLogUpper (D.primeSum y σ) l :=
    ⟨h.1.trans' (by grw [primeSum, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ |2 * y|]
      <;> simp [posPart, abs_of_nonneg]; grw [(lambdaClass_nonneg_and_abs_le ..).2,
      ← nominalWeight_nonneg, le_abs_self y]; simp_all [field])⟩
  unfold Data.mainHeight Data.dirCost Data.jetSize
  exact D.le_of_hasLogBound

end Zeta23Arithmetic.Research.Step4Compression.Continuation
