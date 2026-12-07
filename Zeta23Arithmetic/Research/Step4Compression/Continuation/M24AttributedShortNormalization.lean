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

-- The donor Data.short_forms resolves its local arithmetic lemmas in Data.
-- Keep the factored private proofs in that same namespace.
namespace Data

-- Separate the two arithmetic obligations at the existing compact budget.
-- Both use the same rational normalization witness from the retained donor.
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
private lemma m24_attributed_short_norm {P} (D : Data P) (q : ℚ) (q0 : 0 < q)
    (e : log q = ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      (⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ : ℝ) * log l) :
    ∃ S ⊆ D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ,
      (D.Θ 1 (((q : ℂ) • D.projectedPoincare s) φ)).normSqAt σ ≤
        exp (D.mainHeight - D.m * D.remainder + D.logB * D.budget) := by
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨_, ?_, D.span_short_ramifiedColumns, ?_⟩
  · intro φ k l _ _
    exact ⟨φ.1.2, k.1 l⟩
  · intro φ k s σ
    exact (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
      (S .. ▸ weylNormSq_Bmu_le (B := 2 * log q + D.budget)
      (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans (by
        grw [e, heightPerRow_le, Int.floor_le]
        simp [sub_mul, -mem_filter, -union_singleton]
        grw [sum_allowedLoss_mul_log_le]; ring; simpa using D.le_of_hasLogBound)

/-- Move the scalar through the linear map before testing membership.
The target set need not be closed under complex scalar multiplication. -/
private lemma m24_scaled_image_mem {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (f : V →ₗ[ℂ] W) (a : ℂ) (x : V) (S : Set W)
    (h : a • f x ∈ S) : f (a • x) ∈ S := by
  rw [f.map_smul]
  exact h

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
private lemma m24_attributed_short_index {P} (D : Data P) (q : ℚ)
    (v : ∀ l [Fact l.Prime], ‖(q : ℂ_[l])‖ =
      ‖(l : ℂ_[l])‖ ^ ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋)
    (t : Finset D.G) (n : ℕ) (y : Fin n → D.rows)
    (h : ∀ i, y i ∈ Set.image2 ((q : ℂ) • D.projectedPoincare ·) t D.integralRamified) :
    D.IndexLe y (#t * finrank ℂ D.Column * D.budget) := by
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨fun l ↦ #t * finrank ℂ D.Column * (D.allowedLoss l * log l), ?_, ?_⟩
  · intro U
    grw [← mul_sum, sum_allowedLoss_mul_log_le]
  · intro l _ ι ϑ c
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    obtain ⟨k, hk, K, hK, hB⟩ :=
      exists_indexDvd_Bmu_divisible (D := D) (p := l) (Int.ceil_lt_add_one _)
    let f (s : D.G) : D.ramifiedColumns →ₗ[embValRing] D.rows :=
      ((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing
    let M : Submodule embValRing D.ramifiedColumns :=
      integralColumns.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let N' : Submodule embValRing D.rows :=
      (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    have hcomap (s : D.G) : IndexDvd M (N'.comap (f s)) ((l : embValRing)^k) := by
      refine hK.comap (D.ramifiedColumns.subtype.restrictScalars embValRing) le_rfl ?_
      intro φ _ hφ
      change D.Θ ϑ ((q : ℂ) • D.projectedPoincare s φ) ∈ integralForms ι
      apply m24_scaled_image_mem (D.Θ ϑ) (q : ℂ) (D.projectedPoincare s φ)
        (integralForms ι : Set _)
      refine goodProjTranslate_mem_integralForms (D := D) (ϑ := ϑ)
        (a := (q : ℂ)) (z := D.poincare (D.scaledInclusion φ)) ι ?_ s
      intro g
      erw [weylGauge_smul, congr($(S ..).1 g)]
      simpa [v, weylGauge_smul, ← Int.floor_neg] using (hB _ _ (G ϑ) c _ hφ φ.2).2 g
    have hspan (i : Fin n) :
        y i ∈ span embValRing (Set.image2 (f ·) (↑t : Set D.G)
          (↑M : Set D.ramifiedColumns) ∪ (↑N' : Set D.rows)) := by
      rcases h i with ⟨s, hs, φ, hφ, rfl⟩
      apply subset_span
      left
      refine ⟨s, hs, φ, ?_, rfl⟩
      change (φ : D.Column) ∈ integralColumns
      exact hφ l
    obtain ⟨u, hdet, hu⟩ := IndexDvd.sup (f := f) (N' := N') hcomap t n y hspan
    refine ⟨u, ?_, ?_⟩
    · apply (Valuation.valuationSubring.integers _).le_of_dvd at hdet
      simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at hdet
      grw [← hdet, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
      linarith [mul_le_mul_of_nonneg_right hk (mul_nonneg (#t).cast_nonneg (log_natCast_nonneg l))]
    · intro i
      exact hu i

end Data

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
  refine ⟨q, q0, (q : ℂ) • D.projectedPoincare, rfl, ?_, ?_⟩
  · exact m24_attributed_short_norm D q q0 e
  · intro t n y h
    exact m24_attributed_short_index D q v t n y h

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
