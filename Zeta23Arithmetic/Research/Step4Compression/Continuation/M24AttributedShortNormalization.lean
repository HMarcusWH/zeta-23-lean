/-
Copyright 2026 Anthropic, PBC. Apache License, Version 2.0.
Adapted from Levent Alpöge / Claude / Anthropic, lsernau/grh-lean,
commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Exact donor: Zeta23Arithmetic/New/Endgame/ShortAndEnough.lean
(blob 0602da58bc2b0949aa79da5727f2bf55824c3cdf at 0016331538128badc2ff487a129bf4d8b11944bd).
The normalization and the local-index proof body are reproduced under a fresh
name to make its retained dependencies visible. This is an attributed
reconstruction baseline, NOT an independent proof of those arithmetic
foundations and NOT proof of a strict dependency-cut result.
-/
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

noncomputable section
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
open LinearMap

-- Use the existing compact replay ceiling; the attributed proof and its statement are unchanged.
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Exact normalization receipt, including the actual index bound for every
finite family, every relevant prime and every twist. No old short_forms
proof value is invoked. The source's x^99 projection surcharge is retained
inside its normSqAt_goodProjTranslate_le application and final scale bound. -/
lemma Data.m24_short_normalization_attributed {P} (D : Data P) :
  ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + D.logB * D.budget)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.IndexLe y (#t * finrank ℂ D.Column * D.budget) := by
  obtain ⟨q, q0, e, v⟩ := exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
    (fun l ↦ ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes)
    (D.gain l) 0⌋) (by grind [N_prime]) (by grind [allowedLoss, Int.floor_zero])
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨q, q0, _, rfl, ⟨_, fun φ k l _ _ ↦ ⟨φ.1.2, k.1 l⟩, D.span_short_ramifiedColumns,
    fun φ k s σ ↦ (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
    (S .. ▸ weylNormSq_Bmu_le (B := 2 * log q + D.budget)
    (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans (by
    grw [e, heightPerRow_le, Int.floor_le]
    simp [sub_mul, -mem_filter, -union_singleton]
    grw [sum_allowedLoss_mul_log_le]; ring; simpa using D.le_of_hasLogBound)⟩, fun t n y h ↦
    ⟨fun l ↦ #t * finrank ℂ D.Column * (_ * log l),
    fun U ↦ by grw [← mul_sum, sum_allowedLoss_mul_log_le], fun l _ ι ϑ c ↦
    (exists_indexDvd_Bmu_divisible (Int.ceil_lt_add_one _)).elim fun n a ↦ a.2.elim fun _ b ↦
    (IndexDvd.sup (N' := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)) (f :=
    ((q : ℂ) • D.projectedPoincare · |>.restrictScalars embValRing)) (fun s ↦ b.1.comap
    (D.ramifiedColumns.subtype.restrictScalars _) le_rfl fun φ _ h ↦ congr($((D.Θ ϑ).map_smul ..) ∈
    integralForms ι).mpr (goodProjTranslate_mem_integralForms ι (fun g ↦ by
    erw [weylGauge_smul, congr($(S ..).1 g)]
    simpa [v, weylGauge_smul, ← Int.floor_neg] using (b.2 _ _ (G ϑ) c _ h φ.2).2 g) s)) t _ y
    fun k ↦ subset_span (.inl (Set.image2_subset_left (by exact fun _ ↦ (· l)) (h k)))).imp
    fun u ⟨k, h⟩ ↦ ⟨?_, h⟩⟩⟩
  · apply (Valuation.valuationSubring.integers _).le_of_dvd at k
    simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at k
    grw [← k, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
    linarith [mul_le_mul_of_nonneg_right a.1 (mul_nonneg (#t).cast_nonneg (log_natCast_nonneg l))]

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

/-- Select a basis of the exact union of translated ranges; retain the
actual family, dimension, index and simultaneous conjugate bound. No
additional positivity is required, including the empty selected span. -/
theorem m24_selected_short_attributed (D : Data P) (t : Finset D.G) :
    ∃ (n : ℕ) (y : Fin n → D.rows), LinearIndependent ℂ y ∧
      n=finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) ∧
      (∀ i,y i∈(⨆ s ∈ t,(D.projectedPoincare s).range)) ∧
      D.IndexLe y (t.card*finrank ℂ D.Column*D.budget) ∧
      ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp (n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)) := by
  obtain ⟨q,q0,B,hB,⟨A,hA,hspanA,hsize⟩,hindex⟩ := D.m24_short_normalization_attributed
  let Y := Set.image2 (B ·) t A
  obtain ⟨y,hy,_,hi⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  have hspan : (⨆ s ∈ t,(D.projectedPoincare s).range : Submodule ℂ D.rows)=span ℂ Y := by
    simp [Y,← Set.iUnion_image_left,span_iUnion₂,hspanA]
    simp [hB,range_smul,q0.ne']
  refine ⟨_,y,hi,?_,?_,hindex t _ y (Set.image2_subset_left hA <| hy ·),?_⟩
  · rw [hspan]
  · intro j
    rw [hspan]
    exact subset_span (hy j)
  · intro σ
    exact covolumeSq_le (fun j => by
      obtain ⟨s,_,φ,hφ,hj⟩ := hy j
      simpa [hj] using hsize φ hφ s σ)

/-- Exact old short-family type from the direct-enough input. This source
refactor is attributed and conditional; it is not admitted as S34P.04. -/
theorem m24_exact_short_attributed_of_enough (P : Parameters) (D : Data P)
    (henough : ExactEnough D) : ExactShort D := by
  obtain ⟨_,_,t,ht,hrank⟩ := henough
  obtain ⟨n,y,hi,hn,_,hindex,hV⟩ := m24_selected_short_attributed D t
  rw [← hn] at hrank
  exact ⟨n,y,hi,hrank,⟨_,mul_le_mul_of_nonneg_right ht (Data.HasLogBound.pos D).le,hindex⟩,hV⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
