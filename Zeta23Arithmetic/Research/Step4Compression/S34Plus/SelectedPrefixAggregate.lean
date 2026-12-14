import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedPrefixCompletion
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedPrefixBudget
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49HeightScale

/-!
The original selected-index cap suffices for the literal aggregate budget
on that same family. The construction uses only the original quadratic
near-spanning defect, not the stronger tagged-prefix quartic bound.

The actual bound |mainHeight| ≤ b^3 is supplied by the existing
m49_raw_main_height_abs, an explicitly retained Alpöge / Claude / Anthropic
source reconstruction (lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207).
No new hypothesis is inserted into M48SelectedIndexSupply. These are
conditional, uncompiled candidates; the index supplier is still open.
-/

noncomputable section
open Real Module Parameters LevelPlaces.LevelForm
namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

/-- A coarse sufficient bound for the original logarithmic index cap. -/
theorem selected_log_charge_le {P : Parameters} (D : Data P) :
    log (1 + D.b ^ 2) ≤ 3 * D.logB := by
  have hb : (1000 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hsq : (1 : ℝ) ≤ D.b ^ 2 := by
    have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1000 by norm_num) hb 2
    norm_num at hs
    linarith only [hs]
  have hm := mul_le_mul_of_nonneg_right
    (show (2 : ℝ) ≤ D.b by linarith only [hb]) (sq_nonneg D.b)
  have hcub : 1 + D.b ^ 2 ≤ D.b ^ 3 := by nlinarith only [hsq, hm]
  have hlog := Real.log_le_log (show 0 < 1 + D.b ^ 2 by positivity) hcub
  simpa [Real.log_pow, Data.b] using hlog

/-- Budget on the literal selected prefix and its given fixed completion.
The local index contributes 2δ once in J, and the complement uses its own
m49Q and m49G prices. -/
theorem selected_prefix_aggregate_budget {P : Parameters} (D : Data P)
    (w : M48SelectedPrefix D) (δ : ℝ)
    (hcap : δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget)
    (z : M49FixedCompletion D w.n w.y
      (w.n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) δ) :
    (2 * (D.rowDim : ℝ) + w.n) * (D.logB * D.budget) + 2 * δ +
      m49Q D z.k + (z.k : ℝ) * m49G D - (z.k : ℝ) * D.mainHeight ≤
        w.n * (D.logB ^ 2 * D.budget) := by
  have hb : (1000 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb0 : 0 < D.b := by linarith only [hb]
  have hdim : (w.n : ℝ) + (z.k : ℝ) = D.rowDim := by exact_mod_cast z.dim_eq.symm
  have hk' : (z.k : ℝ) ≤ 4 / D.b ^ 2 * (D.rowDim : ℝ) := by
    nlinarith only [w.near, hdim]
  have hk : (z.k : ℝ) * D.b ^ 2 ≤ 4 * D.rowDim := by
    have hs := mul_le_mul_of_nonneg_right hk' (sq_nonneg D.b)
    have he : (4 / D.b ^ 2 * (D.rowDim : ℝ)) * D.b ^ 2 = 4 * D.rowDim := by
      field_simp [hb0.ne'] <;> ring
    rwa [he] at hs
  have hB : 0 ≤ D.budget := (Data.HasLogBound.pos D).le
  have hmul := mul_le_mul_of_nonneg_right (selected_log_charge_le D)
    (show 0 ≤ (5 : ℝ) * D.rowDim * D.budget by positivity)
  have hδ : δ ≤ 15 * D.rowDim * (D.logB * D.budget) := by
    nlinarith only [hcap, hmul]
  have hell : (64 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hL : D.b ≤ D.logB * D.budget := D.le_of_hasLogBound
  have hC : m49Q D z.k + (z.k : ℝ) * m49G D ≤ (z.k : ℝ) * D.b ^ 3 / 8 := by
    nlinarith only [m49_price_eighth z]
  have paid := selected_near_aggregate_budget D.b D.logB D.rowDim w.n z.k D.budget
    (D.logB * D.budget) D.mainHeight δ (m49Q D z.k + (z.k : ℝ) * m49G D)
    (by linarith only [hb]) (by positivity) (by positivity) hell hL rfl hdim hk hδ
    (m49_raw_main_height_abs P D) hC
  nlinarith only [paid]

/-- The selected-index hypothesis suffices for the exact FullAggregateSupplier
interface as well as the existing exact-short route. It does not construct
or assume any different selected family, price, or twist receipt. -/
theorem joint_aggregate_supply_of_selected_index (hs : M48SelectedIndexSupply) :
    FullAggregateSupplier := by
  intro P D
  obtain ⟨w, δ, hcap, hI⟩ := hs P D
  obtain ⟨c, hc, hcompletion⟩ := selected_prefix_common_completion D
  obtain ⟨z, _, hn, hfull, _, _⟩ := hcompletion w δ hI
  refine ⟨w.n, z.k, w.y,
    w.n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget),
    δ, 2 * δ, m49Q D z.k, m49G D, hn, z.dim_eq.symm, w.independent, hI,
    le_refl _, hfull, ?_⟩
  exact selected_prefix_aggregate_budget D w δ hcap z

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
