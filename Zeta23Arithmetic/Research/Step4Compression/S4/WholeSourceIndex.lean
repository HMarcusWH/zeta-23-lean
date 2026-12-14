import Zeta23Arithmetic.Research.Step4Compression.S4.MarkedSourceCost
import Zeta23Arithmetic.Research.Step4Compression.S4.UniversalSourceDepth

/-!
R3 S4 follow-up: a smaller actual whole-source determinant certificate.

The source cost is derived from the individual marked-operator type, without
calling the old product cap, final marked index, or short-form supplier. The
identity-translate preimage is used once and then transported by the actual
translation-invariance result. The target is the intersection over every
permitted multifold twist, so the local matrix can precede those twists.

The global charge below precedes all places and twists. It retains the one
hybrid rational scale and every finite caller family, including empty and
dependent families. It does not replace the scale's valuation exponent by
the smaller determinant charge. The existing ordinary norm theorem applies
to that unchanged scale independently of the index proof below.

Retained individual marked types, marked gauges, physical transfer and level
Fourier index carry Alpoge / Claude / Anthropic attribution, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0. Their independent
qualification is not supplied by this composition. Candidate source only:
no admission, fresh compiler result or transitive-dependency receipt claimed.
-/
noncomputable section
open Finset Module Parameters Real Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace Data
variable {P : Parameters} (D : Data P)

/-- The entire local integral ramified source, at the identity translate,
has one source index into the intersection of all allowed physical targets.
The real bound is independent of the place and the chosen full mark. -/
theorem m48_whole_source_index {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p) :
    let M : Submodule embValRing D.ramifiedColumns :=
      Data.integralColumns.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let N : Submodule embValRing D.rows :=
      ⨅ (ϑ : D.MFoldTwist) (_ : p.Coprime ϑ.levelNorm),
        (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    ∃ r : ℕ,
      (r : ℝ) ≤ ((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ)) *
        (finrank ℂ D.Column : ℝ) ∧
      IndexDvd M (N.comap
        (((q : ℂ) • D.projectedPoincare 1).restrictScalars embValRing))
        ((p : embValRing)^r) := by
  intro M N
  obtain ⟨r, hr, hidx⟩ :=
    (Data.IsMarked.m48_sharpened_hasType (D := D) hΛ.1).2
  refine ⟨r, hr, hidx.comap
    (D.ramifiedColumns.subtype.restrictScalars embValRing) le_rfl ?_⟩
  intro φ _ hφ
  change (((q : ℂ) • D.projectedPoincare 1) φ) ∈ N
  simp only [N, Submodule.mem_iInf, Submodule.mem_comap]
  intro ϑ hQ
  exact D.m48_marked_physical_integral ι hp hΛ vq ϑ hQ 1 hφ

private theorem m48_marked_source_family_matrix {p : ℕ} [Fact p.Prime]
    (ι : PadicPlace p) (hp : p ∈ D.nonsplitPrimes)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2
      (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    ∃ r : ℕ,
      (r : ℝ) ≤ ((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ)) *
        (finrank ℂ D.Column : ℝ) ∧
      ∃ U : Matrix (Fin n) (Fin n) embValRing,
        U.det ∣ (p : embValRing)^(r * t.card) ∧
        ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm → ∀ i,
          D.Θ ϑ (∑ k, U i k • y k) ∈ integralForms ι := by
  let f (s : D.G) : D.ramifiedColumns →ₗ[embValRing] D.rows :=
    (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)
  let M : Submodule embValRing D.ramifiedColumns :=
    Data.integralColumns.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
  let N : Submodule embValRing D.rows :=
    ⨅ (ϑ : D.MFoldTwist) (_ : p.Coprime ϑ.levelNorm),
      (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
  obtain ⟨r, hr, hidx⟩ := D.m48_whole_source_index ι hp hΛ vq
  have hpre (s : D.G) : N.comap (f s) = N.comap (f 1) := by
    ext φ
    simp only [N, Submodule.mem_comap, Submodule.mem_iInf]
    apply forall_congr'
    intro ϑ
    apply forall_congr'
    intro hQ
    change φ ∈ ((integralForms ι).comap
        ((D.Θ ϑ).restrictScalars embValRing)).comap (f s) ↔
      φ ∈ ((integralForms ι).comap
        ((D.Θ ϑ).restrictScalars embValRing)).comap (f 1)
    rw [D.m48_physical_source_preimage_eq ι q ϑ s]
  have hcomap (s : D.G) : IndexDvd M (N.comap (f s)) ((p : embValRing)^r) := by
    rw [hpre s]
    exact hidx
  have hspan (i : Fin n) :
      y i ∈ span embValRing (Set.image2 (f ·) (↑t : Set D.G)
        (↑M : Set D.ramifiedColumns) ∪ (↑N : Set D.rows)) := by
    obtain ⟨s, hs, φ, hφ, he⟩ := hy i
    apply Submodule.subset_span
    left
    refine ⟨s, hs, φ, ?_, he⟩
    change (φ : D.Column) ∈ Data.integralColumns
    exact hφ p
  obtain ⟨U, hdet, hrows⟩ := IndexDvd.sup (f := f) (N' := N) hcomap t n y hspan
  refine ⟨r, hr, U, by simpa only [← pow_mul] using hdet, ?_⟩
  intro ϑ hQ i
  exact (Submodule.mem_iInf.mp (Submodule.mem_iInf.mp (hrows i) ϑ)) hQ

private theorem m48_marked_source_family_price {p : ℕ} [Fact p.Prime]
    (ι : PadicPlace p) (hp : p ∈ D.nonsplitPrimes)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2
      (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    ∃ U : Matrix (Fin n) (Fin n) embValRing,
      exp (-((t.card : ℝ) *
        (((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ)) *
          (finrank ℂ D.Column : ℝ)) * log (p : ℝ))) ≤ ‖ιₚ U.det‖ ∧
      ∀ i, D.Θ ϑ (∑ k, U i k • y k) ∈ integralForms ι := by
  obtain ⟨r, hr, U, hdet, hrows⟩ :=
    D.m48_marked_source_family_matrix ι hp hΛ vq t y hy
  refine ⟨U, ?_, hrows ϑ hQ⟩
  apply (Valuation.valuationSubring.integers _).le_of_dvd at hdet
  simp [norm_p_eq_inv, ← NNReal.coe_le_coe] at hdet
  grw [← hdet, ← le_log_iff_exp_le] <;> simp [NeZero.pos]
  linarith [mul_le_mul_of_nonneg_right hr
    (mul_nonneg (#t).cast_nonneg (log_natCast_nonneg p))]

private lemma m48_allowedLoss_nonneg (l : ℕ) : 0 ≤ D.allowedLoss l := by
  unfold allowedLoss
  split_ifs
  · unfold loss
    positivity
  · positivity
  · norm_num

/-- A source-derived all-place price for every original finite caller family.
The first existential in IndexLe is the displayed prime-charge function;
its real coefficients have already been fixed before places and twists. -/
theorem m48_whole_source_family_index {q : ℚ}
    (v : ∀ l [Fact l.Prime],
      ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2
      (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    D.IndexLe y
      ((128 / (3 * D.logB) + 1441 / (3 * D.logB^2)) *
        t.card * finrank ℂ D.Column * D.budget) := by
  have hℓ : 0 < D.logB := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (D.le_of_hasLogBound (F := 1))
  let α : ℝ := 128 / (3 * D.logB) + 1 / (3 * D.logB^2)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  let w (l : ℕ) : ℝ :=
    if D.isUnmarkedScalePrime l then 0 else
      if l ∈ D.nonsplitPrimes then α * (D.allowedLoss l * log l)
      else D.allowedLoss l * log l
  have hprice (l : ℕ) : 0 ≤ D.allowedLoss l * log l :=
    mul_nonneg (D.m48_allowedLoss_nonneg l) (log_natCast_nonneg l)
  have hpoint (l : ℕ) : w l ≤ α * (D.allowedLoss l * log l) +
      if l = D.N then D.allowedLoss D.N * log D.N else 0 := by
    by_cases hu : D.isUnmarkedScalePrime l
    · simp only [w, if_pos hu]
      exact add_nonneg (mul_nonneg hα (hprice l))
        (by
          split_ifs
          · exact hprice D.N
          · exact le_rfl)
    · by_cases hs : l ∈ D.nonsplitPrimes
      · simp only [w, if_neg hu, if_pos hs]
        exact le_add_of_nonneg_right (by
          split_ifs
          · exact hprice D.N
          · exact le_rfl)
      · by_cases hN : l = D.N
        · subst l
          simp only [w, if_neg hu, if_neg hs, if_pos rfl]
          exact le_add_of_nonneg_left (mul_nonneg hα (hprice D.N))
        · simp [w, hu, hs, hN, allowedLoss]
  refine ⟨fun l => (t.card : ℝ) * finrank ℂ D.Column * w l, ?_, ?_⟩
  · intro U
    have hsingle : (∑ l ∈ U,
        if l = D.N then D.allowedLoss D.N * log D.N else 0) ≤
          D.allowedLoss D.N * log D.N := by
      by_cases hN : D.N ∈ U <;> simp [hN, hprice D.N]
    have hw : (∑ l ∈ U, w l) ≤
        (α + 480 / D.logB^2) * D.budget := by
      calc
        _ ≤ ∑ l ∈ U, (α * (D.allowedLoss l * log l) +
            if l = D.N then D.allowedLoss D.N * log D.N else 0) :=
          Finset.sum_le_sum (fun l _ => hpoint l)
        _ = α * (∑ l ∈ U, D.allowedLoss l * log l) +
            ∑ l ∈ U, (if l = D.N then D.allowedLoss D.N * log D.N else 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ α * D.budget + D.allowedLoss D.N * log D.N :=
          add_le_add (mul_le_mul_of_nonneg_left (D.sum_allowedLoss_mul_log_le U) hα) hsingle
        _ ≤ α * D.budget + (480 / D.logB^2) * D.budget :=
          add_le_add_left D.m48_level_price_le _
        _ = (α + 480 / D.logB^2) * D.budget := by ring
    rw [← Finset.mul_sum]
    calc
      _ ≤ ((t.card : ℝ) * finrank ℂ D.Column) *
          ((α + 480 / D.logB^2) * D.budget) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by
        dsimp [α]
        field_simp [ne_of_gt hℓ]
        ring
  · intro l _ ι ϑ hQ
    by_cases hu : D.isUnmarkedScalePrime l
    · obtain ⟨U, hdet, hrows⟩ := D.zero_index_of_unmarked_scale ι
        (D.isSmallNonsplit_of_mem_scale hu.1)
        (by simpa only [hybridScaleExponent, if_pos hu] using v l) ϑ hQ t y hy
      exact ⟨U, by simp [w, hu, hdet], hrows⟩
    · by_cases hp : l ∈ D.nonsplitPrimes
      · have hs : D.IsServed l := by
          by_contra hn
          exact hu (D.isUnmarkedScalePrime_of_not_served hp hn)
        obtain ⟨Λ, hΛ⟩ := D.exists_isMarked (D.isSmallNonsplit_of_mem_scale hp).1 hs
        have vq : ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.retainedScaleExponent l := by
          simpa only [hybridScaleExponent, if_neg hu] using v l
        obtain ⟨U, hdet, hrows⟩ :=
          D.m48_marked_source_family_price ι hp hΛ vq ϑ hQ t y hy
        refine ⟨U, ?_, hrows⟩
        have he : (t.card : ℝ) *
            (((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (l : ℝ)) *
              (finrank ℂ D.Column : ℝ)) * log (l : ℝ) =
            (t.card : ℝ) * finrank ℂ D.Column * w l := by
          simp only [w, if_neg hu, if_pos hp, allowedLoss, loss, if_neg hs.2.1,
            mul_one]
          dsimp [α]
          field_simp [ne_of_gt hℓ]
          ring
        simpa only [he] using hdet
      · by_cases hN : l = D.N
        · subst l
          obtain ⟨U, hdet, hrows⟩ := D.m48_level_projected_index ι (v D.N) ϑ hQ t y hy
          exact ⟨U, by simpa only [w, if_neg hu, if_neg hp] using hdet, hrows⟩
        · have hd : l ≠ P.d := fun e => hp (e.symm ▸ D.ramified_mem_nonsplit_scale)
          have hq : ‖(q : ℂ_[l])‖ = 1 := by
            simpa [hybridScaleExponent, hu, retainedScaleExponent, allowedLoss, hp, hN] using v l
          obtain ⟨U, hdet, hrows⟩ := D.unit_index_of_integral_family ι ϑ y (fun i => by
            obtain ⟨s, _, φ, hφ, he⟩ := hy i
            rw [← he]
            exact D.projected_integral_of_unit_scale ι hN hd hq ϑ hQ s hφ)
          exact ⟨U, by simp [w, hu, hp, allowedLoss, hN, hdet], hrows⟩

end Data
