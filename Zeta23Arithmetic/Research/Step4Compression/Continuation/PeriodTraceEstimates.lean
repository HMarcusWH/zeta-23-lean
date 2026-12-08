import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55ActualArchPrice

/-! Apply the local and Archimedean tests to M55's labelled expansion.
The denominator is chosen before the grid datum, twist or local place. -/
noncomputable section
open Fintype Finset Function Real Space Data Parameters
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P : Parameters} (D : Data P)

/-- A single denominator clears every tidy end-period, at every eligible
place. Its size is paid once even when the input pair varies. -/
theorem trace_period_integral : ∃ N ≠ (0 : ℕ), (N : ℝ) ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
    ∀ {ϑ n} {Λ : GridDatum ϑ} {y p} [Fact p.Prime] [PadicPlace p],
      IsTidy n (D.path D.m) Λ → FixedByEndLevels ϑ y → p.Coprime ϑ.levelNorm →
      (∀ z g, weylGauge _ (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) →
      (N : ℂ) * endPeriod Λ y ∈ embValRing := by
  obtain ⟨N, hN, hsize, hlocal⟩ := D.m55_local_invariant_supply
  refine ⟨N, hN, hsize, ?_⟩
  intro ϑ n Λ y p _ _ hΛ hy hp hg
  obtain ⟨q, _, a, ha, heq⟩ := D.m55_actual_trace ϑ hΛ hy
  obtain ⟨S, hS, hterm⟩ := hlocal hp hg
  change ‖ιₚ ((N : ℂ) * endPeriod Λ y)‖ ≤ 1
  rw [heq]
  exact m55_finite_local_bound ιₚ (N : ℂ) a 1 IsUltrametricDist.norm_add_le_max
    (by norm_num) (fun i => D.m55_terminal_test ϑ y S hS ιₚ (N : ℂ) 1 hterm _ (ha i))

/-- The size of the actual finite trace at the trivial twist pays the
coefficient bound at every Archimedean embedding. -/
theorem trace_period_norm {Λ : GridDatum (1 : D.MFoldTwist)} {y}
    (hΛ : IsTidy (4 * D.m + 2 * D.m * D.m) (D.path D.m) Λ) (hy : FixedByEndLevels 1 y)
    (σ : ℂ ≃+* ℂ) {B : Bool → ℝ}
    (hg : ∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) :
    ‖σ (endPeriod Λ y)‖ ≤ exp (25 * D.x ^ 100 * D.b ^ 2) * √(B false) * √(B true) := by
  obtain ⟨q, hq, a, ha, heq⟩ := D.m55_actual_trace 1 hΛ hy
  exact D.m55_arch_full_price_of_trace q hq a ha heq σ B hg

/-- Pay the Archimedean allowance in the coefficient normalizer from the
tighter trace estimate. The numeric comparison uses only the scale bound. -/
theorem trace_period_norm_at_generator_scale {Λ : GridDatum (1 : D.MFoldTwist)} {y}
    (hΛ : IsTidy (4 * D.m + 2 * D.m * D.m) (D.path D.m) Λ) (hy : FixedByEndLevels 1 y)
    (σ : ℂ ≃+* ℂ) {B : Bool → ℝ}
    (hg : ∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) :
    ‖σ (endPeriod Λ y)‖ ≤ exp (D.x ^ 200 * D.b ^ 2) * √(B false) * √(B true) := by
  have hx : 2 ≤ D.x := D.le_of_hasLogBound
  have h25 : (25 : ℝ) ≤ D.x ^ 100 := calc
    _ ≤ (2 : ℝ) ^ 100 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx 100
  have hscale : 25 * D.x ^ 100 ≤ D.x ^ 200 := calc
    _ ≤ D.x ^ 100 * D.x ^ 100 := mul_le_mul_of_nonneg_right h25 (by positivity)
    _ = _ := by ring
  apply (D.trace_period_norm hΛ hy σ hg).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hscale
      (sq_nonneg D.b))) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end Data
