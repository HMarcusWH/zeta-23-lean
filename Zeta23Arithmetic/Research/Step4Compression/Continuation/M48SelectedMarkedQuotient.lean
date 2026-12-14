import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48MarkedQuotientIndex
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedObstruction

/-!
R3-02 follow-up: consume the actual marked physical quotient certificate on
the SAME selected prefix and at the SAME hybrid rational scale.

At a nonsplit prime the retained marked type has charge `3 * loss p`, which is
already `allowedLoss p`. Its global logarithmic sum already includes the level
prime and is bounded by `budget`. The non-diagonal source index certificate
therefore fits the original selected cap without assigning a separate maximal
clearing depth to every caller row.

This is a retained-input dependency cut. It does not reconstruct B051/B052
independently, does not compute a surviving physical depth profile, and does
not assert the optimal determinant index. The earlier broad hybrid index
conclusion remains in source; the proof here exposes the direct marked route
without invoking that conclusion or the closing Bmu index theorem.

Retained attribution: Alpöge / Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
-/

noncomputable section
open Finset Module Real Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Parameters}

/-- Every already selected prefix receives the exact original budget from the
retained marked physical quotient certificate. Charges are fixed before the
place and multifold twist, and the original rows and rational scale are kept. -/
theorem m48_selected_marked_quotient_index (D : Data P) (w : M48SelectedPrefix D) :
    let δ : ℝ := w.t.card * finrank ℂ D.Column * D.budget
    δ ≤ 5 * D.rowDim * log (1 + D.b^2) * D.budget ∧ D.IndexLe w.y δ := by
  intro δ
  constructor
  · exact mul_le_mul_of_nonneg_right w.count
      (Data.HasLogBound.pos D : 0 < D.budget).le
  · refine ⟨fun p => if D.isUnmarkedScalePrime p then 0 else
        w.t.card * finrank ℂ D.Column * (D.allowedLoss p * log p), ?_, ?_⟩
    · intro U
      have heq : (∑ p ∈ U, if D.isUnmarkedScalePrime p then (0 : ℝ) else
          w.t.card * finrank ℂ D.Column * (D.allowedLoss p * log p)) =
          ∑ p ∈ U.filter (fun p => ¬D.isUnmarkedScalePrime p),
            w.t.card * finrank ℂ D.Column * (D.allowedLoss p * log p) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : D.isUnmarkedScalePrime p <;> simp [hp]
      rw [heq, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (D.sum_allowedLoss_mul_log_le _) (by positivity)
    · intro p _ ι ϑ hQ
      by_cases hUnmarked : D.isUnmarkedScalePrime p
      · obtain ⟨A, hdet, hrows⟩ := D.zero_index_of_unmarked_scale ι
          (D.isSmallNonsplit_of_mem_scale hUnmarked.1)
          (by simpa [Data.hybridScaleExponent, hUnmarked] using w.scale p)
          ϑ hQ w.t w.y w.member
        exact ⟨A, by simp [hUnmarked, hdet], hrows⟩
      · by_cases hN : p = D.N
        · subst p
          simpa only [if_neg hUnmarked] using
            D.m48_level_projected_index ι (w.scale D.N) ϑ hQ w.t w.y w.member
        · by_cases hp : p ∈ D.nonsplitPrimes
          · have hServed : D.IsServed p := by
              by_contra hn
              exact hUnmarked (D.isUnmarkedScalePrime_of_not_served hp hn)
            obtain ⟨Λ, hΛ⟩ :=
              D.exists_isMarked (D.isSmallNonsplit_of_mem_scale hp).1 hServed
            have vq : ‖(w.q : ℂ_[p])‖ =
                ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p := by
              simpa only [Data.hybridScaleExponent, if_neg hUnmarked] using w.scale p
            obtain ⟨l, hl, hfamily⟩ :=
              D.m48_marked_physical_family_matrix ι hp hΛ vq
            obtain ⟨A, hdet, hrows⟩ := hfamily w.t w.y w.member
            refine ⟨A, ?_, hrows ϑ hQ⟩
            simp only [if_neg hUnmarked]
            apply (Valuation.valuationSubring.integers _).le_of_dvd at hdet
            simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at hdet
            grw [← hdet, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
            linarith [mul_le_mul_of_nonneg_right hl
              (mul_nonneg (#w.t).cast_nonneg (log_natCast_nonneg p))]
          · have hd : p ≠ P.d := fun e =>
              hp (e.symm ▸ D.ramified_mem_nonsplit_scale)
            have hq : ‖(w.q : ℂ_[p])‖ = 1 := by
              simpa [Data.hybridScaleExponent, hUnmarked, Data.retainedScaleExponent,
                Data.allowedLoss, hp, hN] using w.scale p
            obtain ⟨A, hdet, hrows⟩ := D.unit_index_of_integral_family ι ϑ w.y (by
              intro i
              obtain ⟨s, _, φ, hφ, he⟩ := w.member i
              rw [← he]
              exact D.projected_integral_of_unit_scale ι hN hd hq ϑ hQ s hφ)
            exact ⟨A, by simp [hUnmarked, Data.allowedLoss, hp, hN, hdet], hrows⟩

/-- The served marked determinant allowance is a small explicit fraction of
the actual arithmetic budget. This is a certificate-price identity for every
admissible D; it is not a computed invariant-factor or physical layer profile. -/
theorem m48_served_marked_cost_ratio (D : Data m48ServedParameters) :
    D.allowedLoss 535919 * log (535919 : ℝ) =
      (3 * log (535919 : ℝ) / ((535919 : ℝ) * D.logB)) * D.budget := by
  have hp := (m48_served_example D).1
  have hshort : ¬ D.IsShortPrime 535919 := (m48_served_example D).2.2.1
  have hL : D.logB ≠ 0 := ne_of_gt (Data.HasLogBound.pos D)
  simp only [Data.allowedLoss, if_pos hp, Data.loss, if_neg hshort,
    mul_one, Data.budget]
  field_simp [hL] <;> ring

end Zeta23Arithmetic.Research.Step4Compression.Continuation
