import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ShortWitnessData

/-! Zero-cost local normalization on ramified columns.

The collision estimate, the seesaw identity and integrality of the good
projector used below are the retained Alpöge / Claude arithmetic inputs.
The local result concerns every integral input, before any prefix is selected.
Row lifts quantify over MFoldTwist, as required by Theta and IndexLe; only
the column gauge and seesaw inputs use its underlying Twist.
-/
noncomputable section
open Finset Module Parameters Real Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical

namespace Data
variable {P : Parameters} (D : Data P)

/-- The integer exponent which makes the unmarked collision bound integral. -/
def unmarkedScaleExponent (p : ℕ) : ℤ :=
  ⌈(D.m : ℝ) * D.collisionSum p ∅ + D.loss p - D.gain p⌉

/-- The explicit exponents of the retained attributed scale. -/
def retainedScaleExponent (p : ℕ) : ℤ :=
  ⌊D.allowedLoss p - if p ∈ D.nonsplitPrimes then D.gain p else 0⌋

/-- At these primes one may use the unmarked bound without increasing the
ordinary size of the rational scale. This also applies to some served primes. -/
def isUnmarkedScalePrime (p : ℕ) : Prop :=
  p ∈ D.nonsplitPrimes ∧ D.unmarkedScaleExponent p ≤ D.retainedScaleExponent p

lemma isSmallNonsplit_of_mem_scale {p : ℕ} (h : p ∈ D.nonsplitPrimes) : D.IsSmallNonsplit p := by
  have h' := Finset.mem_filter.mp h
  exact ⟨Nat.lt_ceil.mp (Finset.mem_range.mp h'.1), h'.2.2⟩

lemma isUnmarkedScalePrime_of_not_served {p : ℕ} [Fact p.Prime]
    (hp : p ∈ D.nonsplitPrimes) (unserved : ¬ D.IsServed p) : D.isUnmarkedScalePrime p := by
  have h := D.isSmallNonsplit_of_mem_scale hp
  have := D.hasLogUpper_of_le_of_nonneg h.1.le
  have hL : 1 ≤ D.loss p := (D.le_of_hasLogBound (F := 1)).trans (D.le_loss p)
  have hC := Data.mul_collisionSum_le_loss h unserved
  refine ⟨hp, ?_⟩
  simp only [retainedScaleExponent, allowedLoss, if_pos hp, unmarkedScaleExponent]
  apply Int.le_floor.mpr
  exact (Int.ceil_lt_add_one _).le.trans (by linarith)

/-- The collision sum vanishes at the ramified prime of the quadratic field. -/
lemma collisionSum_ramified_eq_zero : D.collisionSum P.d ∅ = 0 := by
  have hs (τ : D.Φ) (e : ℕ) : ¬ D.IsCollision P.d ∅ τ e :=
    fun hc => hc.ne_and_odd_and_dvd.1 rfl
  simp [collisionSum, hs]

lemma ramified_mem_nonsplit_scale : P.d ∈ D.nonsplitPrimes := by
  have hd : (P.d : ℝ) < D.x₁ := D.lt_of_hasLogBound
  have hχ : chiK P.d P.d ≠ 1 := by simp [chiK]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hd), P.4, hχ⟩

/-- At d the new integer exponent is at least one lower, independent of the
fractional part of the gain. -/
lemma unmarkedScaleExponent_ramified_add_one_le :
    D.unmarkedScaleExponent P.d + 1 ≤ D.retainedScaleExponent P.d := by
  have hp := D.ramified_mem_nonsplit_scale
  have h := D.isSmallNonsplit_of_mem_scale hp
  have := D.hasLogUpper_of_le_of_nonneg h.1.le
  have hL : 1 ≤ D.loss P.d := (D.le_of_hasLogBound (F := 1)).trans (D.le_loss P.d)
  simp only [retainedScaleExponent, allowedLoss, if_pos hp, unmarkedScaleExponent,
    D.collisionSum_ramified_eq_zero, mul_zero, zero_add]
  apply Int.le_floor.mpr
  push_cast
  linarith [Int.ceil_lt_add_one (D.loss P.d - D.gain P.d)]

/-- The unmarked scale makes every translated projected row integral at the
specified prime and every allowed twist and place. No determinant clearing
matrix is needed for additional vectors from the same translate. -/
lemma projected_integral_of_unmarked_scale {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hsmall : D.IsSmallNonsplit p) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.unmarkedScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (s : D.G)
    {φ : D.ramifiedColumns} (hφ : φ ∈ D.integralRamified) :
    D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) ∈ integralForms ι := by
  choose Ψ G S using D.seesaw.choose_spec
  have hv : (φ : D.Column) ∈ integralColumns := hφ p
  have hg := (G ϑ.toTwist).gaugeLe_collisionSum hQ hv hsmall
  have k {β : ℤ} (he : (D.m : ℝ) * D.collisionSum p ∅ + D.loss p - D.gain p ≤ -(β : ℝ)) :
      (p : ℂ) ^ (-β) • D.Bμ ϑ.toTwist (Ψ ϑ.toTwist) (φ : D.Column) ∈ integralFormsAt ⊤ 1 := by
    refine ⟨⟨⟩, fun g => ?_⟩
    erw [weylGauge_smul]
    grw [hg g, he] <;> simp [norm_p_eq_inv, rpow_neg, NeZero.one_le, NeZero.ne]
  have hk := k (β := -D.unmarkedScaleExponent p) (by
    simpa [unmarkedScaleExponent] using
      (Int.le_ceil ((D.m : ℝ) * D.collisionSum p ∅ + D.loss p - D.gain p)))
  change D.Θ ϑ ((q : ℂ) • D.projectedPoincare s φ) ∈ integralForms ι
  rw [(D.Θ ϑ).map_smul]
  refine goodProjTranslate_mem_integralForms (D := D) (ϑ := ϑ)
    (a := (q : ℂ)) (z := D.poincare (D.scaledInclusion φ)) ι ?_ s
  intro g
  erw [weylGauge_smul, congr($(S ϑ.toTwist φ).1 g)]
  simpa [vq, weylGauge_smul] using hk.2 g

/-- Integral rows are cleared simultaneously by the identity. -/
lemma unit_index_of_integral_family {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (ϑ : D.MFoldTwist) {n : ℕ} (y : Fin n → D.rows)
    (h : ∀ i, D.Θ ϑ (y i) ∈ integralForms ι) :
    ∃ u : Matrix (Fin n) (Fin n) embValRing, u.det = 1 ∧
      ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι := by
  refine ⟨1, Matrix.det_one, ?_⟩
  intro i
  have hs : (∑ k, (1 : Matrix (Fin n) (Fin n) embValRing) i k • y k) = y i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Matrix.one_apply, hki, Ne.symm hki]
    · simp
  simpa only [hs] using h i

/-- The determinant at an eligible prime is a unit for any finite input
family, including dependent and empty families. -/
lemma zero_index_of_unmarked_scale {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hsmall : D.IsSmallNonsplit p) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.unmarkedScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (t : Finset D.G) {n : ℕ}
    (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2 ((q : ℂ) • D.projectedPoincare ·) t D.integralRamified) :
    ∃ u : Matrix (Fin n) (Fin n) embValRing, u.det = 1 ∧
      ∀ i, D.Θ ϑ (∑ k, u i k • y k) ∈ integralForms ι := by
  apply D.unit_index_of_integral_family ι ϑ y
  intro i
  obtain ⟨s, _, φ, hφ, he⟩ := hy i
  rw [← he]
  exact D.projected_integral_of_unmarked_scale ι hsmall vq ϑ hQ s hφ

/-- At a prime outside the finite support the scale is a unit. The ordinary
unramified gauge gives integral rows directly at every twist prime to p. -/
lemma projected_integral_of_unit_scale {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hN : p ≠ D.N) (hd : p ≠ P.d) {q : ℚ} (hq : ‖(q : ℂ_[p])‖ = 1)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (s : D.G)
    {φ : D.ramifiedColumns} (hφ : φ ∈ D.integralRamified) :
    D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) ∈ integralForms ι := by
  choose Ψ G S using D.seesaw.choose_spec
  have hv : (φ : D.Column) ∈ integralColumns := hφ p
  have hg := (G ϑ.toTwist).gaugeLe_one hQ hv hN hd
  change D.Θ ϑ ((q : ℂ) • D.projectedPoincare s φ) ∈ integralForms ι
  rw [(D.Θ ϑ).map_smul]
  refine goodProjTranslate_mem_integralForms (D := D) (ϑ := ϑ)
    (a := (q : ℂ)) (z := D.poincare (D.scaledInclusion φ)) ι ?_ s
  intro g
  erw [weylGauge_smul, congr($(S ϑ.toTwist φ).1 g)]
  simpa [hq] using hg g

end Data
