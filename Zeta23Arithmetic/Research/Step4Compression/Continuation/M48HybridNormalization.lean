import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48UnmarkedScale
import Zeta23Arithmetic.Research.Step4Compression.Continuation.TraceNormalization

/-
Copyright 2026 Anthropic, PBC. Apache License, Version 2.0.
The ordinary-place comparison and the exceptional-prime determinant argument
below adapt the Alpöge / Claude arithmetic in New/Endgame/ShortAndEnough.lean
and its M24 reconstruction. The new exponent choice and identity-matrix
branch come from M48UnmarkedScale. The marked-prime and level-prime inputs
are retained. This is a hybrid normalization, not strict M48 independence.
-/
noncomputable section
open Finset Module Parameters Real Submodule LevelPlaces.LevelForm LinearMap
open scoped BigOperators Classical

namespace Data
variable {P : Parameters} (D : Data P)

/-- Use the unmarked exponent when it fits, with the original exponent at all
other primes. The finite support also includes the separately treated level N. -/
def hybridScaleExponent (p : ℕ) : ℤ :=
  if D.isUnmarkedScalePrime p then D.unmarkedScaleExponent p else D.retainedScaleExponent p

lemma hybridScaleExponent_le (p : ℕ) : D.hybridScaleExponent p ≤ D.retainedScaleExponent p := by
  by_cases h : D.isUnmarkedScalePrime p
  · simpa [hybridScaleExponent, h] using h.2
  · simp [hybridScaleExponent, h]

lemma hybridScaleExponent_ramified_add_one_le :
    D.hybridScaleExponent P.d + 1 ≤ D.retainedScaleExponent P.d := by
  have h := D.unmarkedScaleExponent_ramified_add_one_le
  have eligible : D.isUnmarkedScalePrime P.d := ⟨D.ramified_mem_nonsplit_scale, by omega⟩
  simpa [hybridScaleExponent, eligible] using h

/-- One positive rational realizes all exponents, with the ordinary logarithm
bounded by the logarithm of the explicit original scale. -/
lemma exists_hybrid_rational_scale : ∃ q > (0 : ℚ),
    log q + log P.d ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N}, (D.retainedScaleExponent l : ℝ) * log l ∧
    ∀ l [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l := by
  obtain ⟨q, hq, eqlog, hv⟩ := exists_rat_log_eq_and_padic_norm_eq
    (D.nonsplitPrimes ∪ {D.N}) D.hybridScaleExponent (by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_filter.mp hp).2.1
      · rcases Finset.mem_singleton.mp hp with rfl
        exact D.N_prime) (by
      intro p hp
      have hs : p ∉ D.nonsplitPrimes := fun h => hp (Finset.mem_union.mpr (Or.inl h))
      have hn : p ≠ D.N := by intro h; subst p; simp at hp
      have hno : ¬ D.isUnmarkedScalePrime p := fun h => hs h.1
      simp [hybridScaleExponent, hno, retainedScaleExponent, allowedLoss, hs, hn])
  let U := D.nonsplitPrimes ∪ {D.N}
  have hd : P.d ∈ U := Finset.mem_union.mpr (Or.inl D.ramified_mem_nonsplit_scale)
  have nonneg (l : ℕ) : 0 ≤ (D.retainedScaleExponent l : ℝ) * log l -
      (D.hybridScaleExponent l : ℝ) * log l := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast D.hybridScaleExponent_le l)
      (Real.log_natCast_nonneg l))
  have hs := Finset.single_le_sum (s := U) (fun l _ => nonneg l) hd
  rw [Finset.sum_sub_distrib] at hs
  have he : (D.hybridScaleExponent P.d : ℝ) + 1 ≤ D.retainedScaleExponent P.d := by
    exact_mod_cast D.hybridScaleExponent_ramified_add_one_le
  have he' := mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg P.d)
  refine ⟨q, hq, ?_, hv⟩
  rw [eqlog]
  dsimp [U] at hs
  linarith

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma hybrid_short_norm (q : ℚ) (q0 : 0 < q)
    (e : log q + log P.d ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N}, (D.retainedScaleExponent l : ℝ) * log l) :
    ∃ S ⊆ D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ,
      (D.Θ 1 (((q : ℂ) • D.projectedPoincare s) φ)).normSqAt σ ≤
        exp (D.mainHeight - D.m * D.remainder + D.logB * D.budget - 2 * log P.d) := by
  have el := (le_sub_iff_add_le).mpr e
  choose Ψ G S using D.seesaw.choose_spec
  refine ⟨_, ?_, D.span_short_ramifiedColumns, ?_⟩
  · intro φ k l _ _
    exact ⟨φ.1.2, k.1 l⟩
  · intro φ k s σ
    unfold retainedScaleExponent at el
    exact (map_smul (D.projectedPoincare s) .. ▸ normSqAt_goodProjTranslate_le
      (S .. ▸ weylNormSq_Bmu_le (B := 2 * log q + D.budget)
      (G 1) (by simpa [two_mul, exp_add, exp_log, q0, sq] using k.2 σ ·) ·)).trans (by
        grw [el, heightPerRow_le, Int.floor_le]
        simp [sub_mul, -mem_filter, -union_singleton]
        grw [sum_allowedLoss_mul_log_le]; ring; simpa using D.le_of_hasLogBound)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The arithmetic column bound transports to the projected rows by the
seesaw and the finite sum of translated column lattices. -/
private lemma m48_projected_index_of_column_bound {l : ℕ} [Fact l.Prime] (ι : PadicPlace l)
    {q : ℚ} (v : ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.retainedScaleExponent l)
    (ϑ : D.MFoldTwist) (c : l.Coprime ϑ.levelNorm) (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (h : ∀ i, y i ∈ Set.image2 ((q : ℂ) • D.projectedPoincare ·) t D.integralRamified)
    (columns : ∀ {β : ℤ}, (β : ℝ) < (if l ∈ D.nonsplitPrimes then D.gain l else 0) -
        D.allowedLoss l + 1 → ∃ k : ℕ, (k : ℝ) ≤ D.allowedLoss l * finrank ℂ D.Column ∧ ∃ K,
      IndexDvd (Data.integralColumns (D := D)) K ((l : embValRing)^k) ∧
        ∀ ϑ Ψ, IsGoodDatum ϑ Ψ → l.Coprime ϑ.levelNorm → ∀ φ ∈ K, φ ∈ D.ramifiedColumns →
          (l : ℂ)^(-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1) :
    ∃ u : Matrix (Fin n) (Fin n) embValRing,
      exp (-(t.card * finrank ℂ D.Column * (D.allowedLoss l * log l))) ≤ ‖ιₚ u.det‖ ∧
      ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι := by
  unfold retainedScaleExponent at v
  choose Ψ G S using D.seesaw.choose_spec
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨k, hk, K, hK, hB⟩ :=
    columns (Int.ceil_lt_add_one _)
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
    rw [(D.Θ ϑ).map_smul]
    refine goodProjTranslate_mem_integralForms (D := D) (ϑ := ϑ)
      (a := (q : ℂ)) (z := D.poincare (D.scaledInclusion φ)) ι ?_ s
    intro g
    erw [weylGauge_smul, congr($(S ϑ.toTwist φ).1 g)]
    simpa [v, weylGauge_smul, ← Int.floor_neg] using (hB ϑ.toTwist (Ψ ϑ.toTwist) (G ϑ.toTwist) c _ hφ φ.2).2 g
  have hspan (i : Fin n) :
      y i ∈ span embValRing (Set.image2 (f ·) (↑t : Set D.G)
        (↑M : Set D.ramifiedColumns) ∪ (↑N' : Set D.rows)) := by
    obtain ⟨s, hs, φ, hφ, he⟩ := h i
    apply subset_span
    left
    refine ⟨s, hs, φ, ?_, he⟩
    change (φ : D.Column) ∈ integralColumns
    exact hφ l
  obtain ⟨u, hdet, hu⟩ := IndexDvd.sup (f := f) (N' := N') hcomap t n y hspan
  refine ⟨u, ?_, hu⟩
  apply (Valuation.valuationSubring.integers _).le_of_dvd at hdet
  simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at hdet
  grw [← hdet, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
  linarith [mul_le_mul_of_nonneg_right hk (mul_nonneg (#t).cast_nonneg (log_natCast_nonneg l))]

/-- The level prime splits by its defining congruence. -/
lemma m48_level_not_nonsplit : D.N ∉ D.nonsplitPrimes := fun h =>
  (Finset.mem_filter.mp h).2.2 (P.chiK_eq_one_of_modEq_one D.N_modEq_one)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The level Fourier preimage has logarithmic cost at most
`|t| · dim(Column) · 4mfb · log N` on these very rows. -/
lemma m48_level_projected_index (ι : PadicPlace D.N) {q : ℚ}
    (v : ‖(q : ℂ_[D.N])‖ = ‖(D.N : ℂ_[D.N])‖ ^ D.hybridScaleExponent D.N)
    (ϑ : D.MFoldTwist) (c : D.N.Coprime ϑ.levelNorm) (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (h : ∀ i, y i ∈ Set.image2 ((q : ℂ) • D.projectedPoincare ·) t D.integralRamified) :
    ∃ u : Matrix (Fin n) (Fin n) embValRing,
      exp (-(t.card * finrank ℂ D.Column * (D.allowedLoss D.N * log D.N))) ≤ ‖ιₚ u.det‖ ∧
      ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι := by
  have hs := D.m48_level_not_nonsplit
  have hu : ¬ D.isUnmarkedScalePrime D.N := fun e => hs e.1
  apply D.m48_projected_index_of_column_bound ι
    (by simpa only [hybridScaleExponent, ite_eq_right hu] using v) ϑ c t y h
  intro β hc
  have hNprice : D.allowedLoss D.N = 4 * (D.m : ℝ) * (D.f : ℝ) * D.b := by
    unfold allowedLoss
    rw [if_neg hs, if_pos rfl]
  simp only [hNprice, if_neg hs, zero_sub] at hc ⊢
  have hf : 1 ≤ D.m * D.f * D.b := D.le_of_hasLogBound
  have hβ : 3 * (D.m : ℝ) * (D.f : ℝ) * D.b ≤ -(β : ℝ) := by
    linarith only [hc, hf]
  have k {ϑ Ψ φ} {a : ℝ} (hg : GaugeLe 1 (D.N ^ a) (D.Bμ ϑ Ψ φ)) (e : a ≤ -β) :
      (D.N : ℂ)^(-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := ⟨⟨⟩, fun g ↦ by
    erw [weylGauge_smul]; grw [hg g, e] <;> simp [norm_p_eq_inv, rpow_neg, NeZero.one_le, NeZero.ne]⟩
  obtain ⟨e, he, hF⟩ := D.exists_indexDvd_fourierOp_pow
  exact ⟨e, he, _, hF.comap _ le_rfl fun _ _ ↦ mem_comap.2,
    fun _ _ G _ _ hK r ↦ k (D.gaugeLe_Bmu_at_N _ G r hK) hβ⟩

/-- Pay only the primes outside the entire unmarked class. -/
lemma hybrid_short_index {q : ℚ}
    (v : ∀ l [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (h : ∀ i, y i ∈ Set.image2 ((q : ℂ) • D.projectedPoincare ·) t D.integralRamified) :
    D.IndexLe y (t.card * finrank ℂ D.Column * D.budget) := by
  refine ⟨fun l => if D.isUnmarkedScalePrime l then 0 else
    t.card * finrank ℂ D.Column * (D.allowedLoss l * log l), ?_, ?_⟩
  · intro U
    have heq : (∑ l ∈ U, if D.isUnmarkedScalePrime l then (0 : ℝ) else
        t.card * finrank ℂ D.Column * (D.allowedLoss l * log l)) =
        ∑ l ∈ U.filter (fun l => ¬ D.isUnmarkedScalePrime l),
          t.card * finrank ℂ D.Column * (D.allowedLoss l * log l) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : D.isUnmarkedScalePrime l <;> simp [hl]
    rw [heq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (D.sum_allowedLoss_mul_log_le _) (by positivity)
  · intro l _ ι ϑ hQ
    by_cases hl : D.isUnmarkedScalePrime l
    · have hloc := D.zero_index_of_unmarked_scale ι (D.isSmallNonsplit_of_mem_scale hl.1)
        (by simpa [hybridScaleExponent, hl] using v l) ϑ hQ t y h
      obtain ⟨u, hu, hi⟩ := hloc
      exact ⟨u, by simp [hl, hu], hi⟩
    · by_cases hard : l = D.N ∨ l ∈ D.nonsplitPrimes
      · simpa only [if_neg hl] using D.m48_projected_index_of_column_bound ι
          (by simpa [hybridScaleExponent, hl] using v l) ϑ hQ t y h
          (fun {_} hc => exists_indexDvd_Bmu_divisible (D := D) (p := l) hc)
      · have hN : l ≠ D.N := fun e => hard (Or.inl e)
        have hout : l ∉ D.nonsplitPrimes := fun e => hard (Or.inr e)
        have hd : l ≠ P.d := fun e => hout (e.symm ▸ D.ramified_mem_nonsplit_scale)
        have hprice : D.allowedLoss l = 0 := by
          unfold allowedLoss
          rw [if_neg hout, if_neg hN]
        have hret : D.retainedScaleExponent l = 0 := by
          rw [retainedScaleExponent, hprice, ite_eq_right hout, sub_zero, Int.floor_zero]
        have hq : ‖(q : ℂ_[l])‖ = 1 := by
          rw [v l, hybridScaleExponent, if_neg hl, hret, zpow_zero]
        obtain ⟨u, hdet, hu⟩ := D.unit_index_of_integral_family ι ϑ y (fun i => by
          obtain ⟨s, _, φ, hφ, he⟩ := h i
          rw [← he]
          exact D.projected_integral_of_unit_scale ι hN hd hq ϑ hQ s hφ)
        exact ⟨u, by simp [if_neg hl, hprice, hdet], hu⟩

end Data

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Parameters}

/-- The actual hybrid normalization carries its prescribed finite-place
valuations, so the zero-index and ramified savings can be applied to this
specific witness after the construction. -/
theorem exists_m48_hybrid_normalization_sharp (D : Data P) :
    ∃ w : M48Normalization D,
      (∀ l [Fact l.Prime], ‖(w.q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l) ∧
      ∀ φ ∈ w.S, ∀ s (σ : ℂ ≃+* ℂ), (D.Θ 1 (m48ScaledMap D w.q s φ)).normSqAt σ ≤
        exp (D.mainHeight - D.m * D.remainder + D.logB * D.budget - 2 * log P.d) := by
  obtain ⟨q, hq, hlog, hv⟩ := D.exists_hybrid_rational_scale
  obtain ⟨S, hS, hspan, hnorm⟩ := D.hybrid_short_norm q hq hlog
  let w : M48Normalization D := ⟨q, hq, S, hS, hspan,
    fun φ hφ s σ => (hnorm φ hφ s σ).trans (Real.exp_le_exp.mpr
      (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg P.d)))),
    fun t _ y h => D.hybrid_short_index hv t y h⟩
  exact ⟨w, hv, hnorm⟩

theorem exists_m48_hybrid_normalization (D : Data P) :
    ∃ w : M48Normalization D, ∀ l [Fact l.Prime],
      ‖(w.q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l := by
  obtain ⟨w, hv, _⟩ := exists_m48_hybrid_normalization_sharp D
  exact ⟨w, hv⟩

/-- The shared-prefix supply constructed from the hybrid M48 witness under
the original marked and level-prime inputs. -/
theorem m50_tagged_supply_of_m48_hybrid : M50TaggedSupply :=
  taggedSupply_iff_normalization_via_trace.mpr fun _ D =>
    ⟨(exists_m48_hybrid_normalization D).choose⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
