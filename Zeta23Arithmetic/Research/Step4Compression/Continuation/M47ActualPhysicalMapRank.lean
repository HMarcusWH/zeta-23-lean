import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47ActualMapRank
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitDefs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Actual physical transport of the projected Poincare rank.

The literal fixture was frozen in commit
f479810e046e0714289dca06d559a50691aa37c3 before this candidate file was
written. This is a work-in-progress candidate, not an elaboration or
qualification receipt.

The caller's positive rational q is retained. Original all-twist theta
injectivity preserves the actual scaled image rank. The coordinate result
uses the original theta-one range restriction and the caller's fixed bases.
It concerns a nonzero complex entry; no valuation-quotient pivot or
affordability conclusion is asserted.

The original theta map and its injectivity are attributed to Alpöge /
Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
-/
noncomputable section
open Module LinearMap Submodule

namespace Data
variable {P} (D : Data P)

/-- Restrict the original theta map to the actual scaled projected image.
Its injectivity preserves this image rank exactly. -/
private lemma m47_actual_physical_rank_eq (q : ℚ) (hq : 0 < q)
    (ϑ : D.MFoldTwist) (s : D.G) :
    finrank ℂ ((D.Θ ϑ) ∘ₗ ((q : ℂ) • D.projectedPoincare s)).range =
      finrank ℂ (D.projectedPoincare s).range := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hTheta : Function.Injective (D.Θ ϑ) :=
    (D.iotaAtLevel_injective ϑ).comp D.rows.subtype_injective
  let f : D.ramifiedColumns →ₗ[ℂ] D.rows := (q : ℂ) • D.projectedPoincare s
  change finrank ℂ ((D.Θ ϑ) ∘ₗ f).range = _
  calc
    _ = finrank ℂ ((D.Θ ϑ).domRestrict f.range).range := by
      rw [LinearMap.range_comp, LinearMap.range_domRestrict]
    _ = finrank ℂ f.range :=
      LinearMap.finrank_range_of_inj (hTheta.comp f.range.subtype_injective)
    _ = finrank ℂ (D.projectedPoincare s).range := by
      change finrank ℂ ((q : ℂ) • D.projectedPoincare s).range = _
      rw [LinearMap.range_smul _ _ hqC]

/-- The literal lower bound survives the same rational scale and every
original multifold theta lift. -/
lemma m47_actual_physical_rank_lower_candidate (q : ℚ) (hq : 0 < q)
    (ϑ : D.MFoldTwist) (s : D.G) :
    (1 - (5001 / 1000 : ℝ) * (D.b ^ 4)⁻¹) * (finrank ℂ D.Column : ℝ) ≤
      (finrank ℂ ((D.Θ ϑ) ∘ₗ ((q : ℂ) • D.projectedPoincare s)).range : ℝ) := by
  rw [D.m47_actual_physical_rank_eq q hq ϑ s]
  exact D.m47_actual_projected_rank_lower_candidate s

/-- Positive rank of the actual scaled physical image, for every twist. -/
lemma m47_actual_physical_rank_pos_candidate (q : ℚ) (hq : 0 < q)
    (ϑ : D.MFoldTwist) (s : D.G) :
    0 < finrank ℂ ((D.Θ ϑ) ∘ₗ ((q : ℂ) • D.projectedPoincare s)).range := by
  rw [D.m47_actual_physical_rank_eq q hq ϑ s]
  exact D.m47_actual_projected_rank_pos_candidate s

/-- Original theta injectivity and the same nonzero scale retain the literal
actual-map nonzero conclusion. -/
lemma m47_actual_physical_ne_zero_candidate (q : ℚ) (hq : 0 < q)
    (ϑ : D.MFoldTwist) (s : D.G) :
    (D.Θ ϑ) ∘ₗ ((q : ℂ) • D.projectedPoincare s) ≠ 0 := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hTheta : Function.Injective (D.Θ ϑ) :=
    (D.iotaAtLevel_injective ϑ).comp D.rows.subtype_injective
  intro hz
  have hscaled : ((q : ℂ) • D.projectedPoincare s) = 0 := by
    apply LinearMap.ext
    intro x
    apply hTheta
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
      using LinearMap.congr_fun hz x
  have hrange : (D.projectedPoincare s).range = ⊥ := by
    rw [← LinearMap.range_smul (D.projectedPoincare s) (q : ℂ) hqC]
    exact LinearMap.range_eq_bot.mpr hscaled
  exact D.m47_actual_projected_ne_zero_candidate s (LinearMap.range_eq_bot.mp hrange)

/-- In fixed bases of the original ramified source and the actual theta-one
range, the literal scaled physical map has a nonzero complex matrix entry. -/
lemma m47_actual_physical_coordinate_nonzero_candidate (q : ℚ) (hq : 0 < q)
    (s : D.G)
    (p : Basis (Fin (finrank ℂ D.ramifiedColumns)) ℂ D.ramifiedColumns)
    (b : Basis (Fin (finrank ℂ D.m47LiftedRows)) ℂ D.m47LiftedRows) :
    ∃ (i : Fin (finrank ℂ D.m47LiftedRows))
      (j : Fin (finrank ℂ D.ramifiedColumns)),
      LinearMap.toMatrix p b
        (D.m47LiftMap ∘ₗ ((q : ℂ) • D.projectedPoincare s)) i j ≠ 0 := by
  classical
  let A : D.ramifiedColumns →ₗ[ℂ] D.m47LiftedRows :=
    D.m47LiftMap ∘ₗ ((q : ℂ) • D.projectedPoincare s)
  have hA : A ≠ 0 := by
    intro hz
    apply D.m47_actual_physical_ne_zero_candidate q hq 1 s
    apply LinearMap.ext
    intro x
    exact congrArg (fun y : D.m47LiftedRows => y.1) (LinearMap.congr_fun hz x)
  change ∃ i j, LinearMap.toMatrix p b A i j ≠ 0
  by_contra hentry
  have hmatrix : LinearMap.toMatrix p b A = 0 := by
    ext i j
    by_contra hij
    exact hentry ⟨i, j, hij⟩
  apply hA
  apply (LinearMap.toMatrix p b).injective
  simpa only [map_zero] using hmatrix

end Data
