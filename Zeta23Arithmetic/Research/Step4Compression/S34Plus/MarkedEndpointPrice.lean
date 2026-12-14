import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48MarkedIntermediate

/-!
R3-03 follow-up: a uniform arithmetic price for the actual marked endpoint.

The new comparison bounds the literal repeated marked-fiber sum by
`(129 / logB) * loss p * dim Column`.  It then consumes the R3-02 actual
intermediate-family matrix at `a = jetCeil p`, where the residual scalar is
one.  The same rational scale, translate set and caller rows are retained.
The displayed real price is independent of the place and full mark, and the
matrix at each place is chosen before every permitted multifold twist.

Retained B051/B052 arithmetic attribution: Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
The R3-02 matrix uses the single-mark HasType theorem and physical transfer;
those specialist inputs are not independently reconstructed here.  No call
to the excluded product-endpoint HasType or closing Bmu-index theorem is
made.  Source inspection alone does not establish transitive dependency or
forbidden-origin exclusion.  Status: CANDIDATE_UNCOMPILED.
-/

noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace Data
variable {P : Parameters} (D : Data P)

/-- The literal repeated marked-fiber charge has a logarithmic saving over
one unit of `loss`.  This uses the actual fiber disjointness and scale data;
it does not use a marked product endpoint index theorem. -/
theorem m48_marked_endpoint_raw_cost_le {p : ℕ} [hp : Fact p.Prime]
    (ι : PadicPlace p) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    ((List.replicate D.m Λ.attach.toList).flatten.map fun u =>
      (128 * D.markExponent u.1 * (D.logB / (D.m * p)) +
        1 / D.x ^ 14 * D.jetCeil p + D.x ^ 40) * finrank ℂ D.Column).sum ≤
      (129 / D.logB) * D.loss p * finrank ℂ D.Column := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hm0 : 0 < (D.m : ℝ) := HasLogBound.pos D
  have hA0 : 0 < (D.a : ℝ) := HasLogBound.pos D
  have hL0 : 0 < D.logB := HasLogBound.pos D
  have hx0 : 0 < D.x := Real.exp_pos _
  have hx1 : (1 : ℝ) ≤ D.x := D.le_of_hasLogBound
  have hL4 : (4 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  letI : D.HasLogUpper (p : ℝ) D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hΛ.nonsplit.1.le
  have hmf : (D.m : ℝ)^2 * D.f ≤ D.x^14 := D.le_of_hasLogBound
  have hmp : (D.m : ℝ) * p * D.x^40 ≤ D.a := D.le_of_hasLogBound
  have hx40 : (1 : ℝ) ≤ D.x^40 := one_le_pow₀ hx1
  have hx14 : (1 : ℝ) ≤ D.x^14 := one_le_pow₀ hx1
  have hmp0 : (D.m : ℝ) * p ≤ D.a := by
    calc
      (D.m : ℝ) * p ≤ (D.m : ℝ) * p * D.x^40 := by
        simpa using mul_le_mul_of_nonneg_left hx40
          (mul_nonneg hm0.le hp0.le)
      _ ≤ D.a := hmp
  have hmp14 : (D.m : ℝ) * p ≤ (D.a : ℝ) * D.x^14 :=
    hmp0.trans (by simpa using mul_le_mul_of_nonneg_left hx14 hA0.le)
  have hfibNat : (∑ l ∈ Λ, D.markExponent l) ≤ D.a * D.f := by
    calc
      (∑ l ∈ Λ, D.markExponent l) =
          D.a * ∑ l ∈ Λ, #{τ ∈ D.tops | D.inducedPlace τ = l} := by
        simp only [Data.markExponent, Finset.mul_sum]
      _ = D.a * #{τ ∈ D.tops | D.inducedPlace τ ∈ Λ} := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
      _ ≤ D.a * D.f := Nat.mul_le_mul_left _
        ((Finset.card_filter_le _ _).trans (Finset.card_le_univ _))
  have hfib : (∑ l ∈ Λ, (D.markExponent l : ℝ)) ≤ (D.a : ℝ) * D.f := by
    exact_mod_cast hfibNat
  have hcard : (Λ.card : ℝ) ≤ D.f := by exact_mod_cast hΛ.card_le
  have hjet : (D.jetCeil p : ℝ) ≤
      2 * (D.m : ℝ) * D.f * D.a / p + 1 := by
    have hceil := (Nat.ceil_lt_add_one
      (show 0 ≤ (D.m : ℝ) * (2 * D.f * D.a / p) by positivity)).le
    simpa only [Data.jetCeil] using
      hceil.trans_eq (by ring :
        (D.m : ℝ) * (2 * D.f * D.a / p) + 1 =
          2 * (D.m : ℝ) * D.f * D.a / p + 1)
  have hratio1 : 2 * (D.m : ℝ)^2 * D.f / D.x^14 ≤ 2 := by
    apply (div_le_iff₀ (pow_pos hx0 _)).mpr
    nlinarith [hmf]
  have hratio2 : (D.m : ℝ) * p / ((D.a : ℝ) * D.x^14) ≤ 1 := by
    exact (div_le_one (mul_pos hA0 (pow_pos hx0 _))).mpr hmp14
  have hratio3 : (D.m : ℝ) * p * D.x^40 / D.a ≤ 1 := by
    exact (div_le_one hA0).mpr hmp
  have hbracket :
      128 * D.logB + 2 * (D.m : ℝ)^2 * D.f / D.x^14 +
        (D.m : ℝ) * p / ((D.a : ℝ) * D.x^14) +
        (D.m : ℝ) * p * D.x^40 / D.a ≤ 129 * D.logB := by
    linarith
  have henvelope :
      128 * (D.a : ℝ) * D.f * D.logB / p +
        (D.m : ℝ) * D.f * ((D.jetCeil p : ℝ) / D.x^14 + D.x^40) ≤
      129 * (D.a : ℝ) * D.f * D.logB / p := by
    calc
      128 * (D.a : ℝ) * D.f * D.logB / p +
          (D.m : ℝ) * D.f * ((D.jetCeil p : ℝ) / D.x^14 + D.x^40) ≤
        128 * (D.a : ℝ) * D.f * D.logB / p +
          (D.m : ℝ) * D.f *
            ((2 * (D.m : ℝ) * D.f * D.a / p + 1) / D.x^14 + D.x^40) := by
          gcongr <;> exact hjet
      _ = ((D.a : ℝ) * D.f / p) *
          (128 * D.logB + 2 * (D.m : ℝ)^2 * D.f / D.x^14 +
            (D.m : ℝ) * p / ((D.a : ℝ) * D.x^14) +
            (D.m : ℝ) * p * D.x^40 / D.a) := by
          field_simp [ne_of_gt hp0, ne_of_gt hA0, ne_of_gt hx0] <;> ring
      _ ≤ ((D.a : ℝ) * D.f / p) * (129 * D.logB) :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)
      _ = 129 * (D.a : ℝ) * D.f * D.logB / p := by ring
  have hloss : 129 * (D.a : ℝ) * D.f * D.logB / p ≤
      (129 / D.logB) * D.loss p := by
    calc
      129 * (D.a : ℝ) * D.f * D.logB / p =
          (129 / D.logB) * (D.f * D.logB^2 * (D.a / p)) := by
        field_simp [ne_of_gt hp0, ne_of_gt hL0] <;> ring
      _ ≤ (129 / D.logB) * D.loss p :=
        mul_le_mul_of_nonneg_left (D.le_loss p) (by positivity)
  have hraw :
      ((List.replicate D.m Λ.attach.toList).flatten.map fun u =>
        (128 * D.markExponent u.1 * (D.logB / (D.m * p)) +
          1 / D.x^14 * D.jetCeil p + D.x^40) * finrank ℂ D.Column).sum =
      (128 * (∑ l ∈ Λ, (D.markExponent l : ℝ)) * D.logB / p +
        (D.m : ℝ) * Λ.card * ((D.jetCeil p : ℝ) / D.x^14 + D.x^40)) *
          finrank ℂ D.Column := by
    simp [Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc, ← Finset.mul_sum,
      ← Nat.cast_sum, Finset.sum_attach, -List.map_subtype] <;>
      field_simp [ne_of_gt hm0, ne_of_gt hp0, ne_of_gt hx0] <;> ring
  rw [hraw]
  have hfirst :
      128 * (∑ l ∈ Λ, (D.markExponent l : ℝ)) * D.logB / p +
          (D.m : ℝ) * Λ.card * ((D.jetCeil p : ℝ) / D.x^14 + D.x^40) ≤
        128 * (D.a : ℝ) * D.f * D.logB / p +
          (D.m : ℝ) * D.f * ((D.jetCeil p : ℝ) / D.x^14 + D.x^40) := by
    have hfirstTerm :
        128 * (∑ l ∈ Λ, (D.markExponent l : ℝ)) * D.logB / p ≤
          128 * ((D.a : ℝ) * D.f) * D.logB / p := by
      gcongr <;> exact hfib
    have hsecondTerm :
        (D.m : ℝ) * Λ.card * ((D.jetCeil p : ℝ) / D.x^14 + D.x^40) ≤
          (D.m : ℝ) * D.f * ((D.jetCeil p : ℝ) / D.x^14 + D.x^40) := by
      gcongr <;> exact hcard
    simpa only [mul_assoc] using add_le_add hfirstTerm hsecondTerm
  exact mul_le_mul_of_nonneg_right (hfirst.trans (henvelope.trans hloss))
    (Nat.cast_nonneg _)

/-- At the actual marked endpoint the residual power disappears.  The raw
source charge bounds a determinant divisor and gives a place-independent real
price for the original finite family.  At the fixed place one matrix clears
every permitted multifold twist. -/
theorem m48_marked_endpoint_local_matrix {p : ℕ} [hp' : Fact p.Prime]
    (ι : PadicPlace p) (hp : p ∈ D.nonsplitPrimes)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2
      (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    ∃ l : ℕ,
      (l : ℝ) ≤ (129 / D.logB) * D.loss p * finrank ℂ D.Column ∧
      ∃ B : Matrix (Fin n) (Fin n) embValRing,
        B.det ∣ (p : embValRing)^(l * t.card) ∧
        exp (-((129 / D.logB) * D.loss p * finrank ℂ D.Column *
          (t.card : ℝ) * log (p : ℝ))) ≤ ‖ιₚ B.det‖ ∧
        ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm → ∀ i,
          D.Θ ϑ (∑ k, B i k • y k) ∈ integralForms ι := by
  obtain ⟨l, hl, H⟩ := D.m48_marked_intermediate_family_matrix
    ι hp hΛ vq (D.jetCeil p) le_rfl
  obtain ⟨B, hdet, hrows⟩ := H t y hy
  have hl' : (l : ℝ) ≤ (129 / D.logB) * D.loss p * finrank ℂ D.Column :=
    hl.trans (D.m48_marked_endpoint_raw_cost_le ι hΛ.1)
  refine ⟨l, hl', B, hdet, ?_, ?_⟩
  · have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp'.out.pos
    have hval : ((p : ℝ)⁻¹)^(l * t.card) ≤ ‖ιₚ B.det‖ := by
      have h := hdet
      apply (Valuation.valuationSubring.integers _).le_of_dvd at h
      simpa [norm_p_eq_inv, ← NNReal.coe_le_coe] using h
    have hcost : ((l * t.card : ℕ) : ℝ) * log (p : ℝ) ≤
        (129 / D.logB) * D.loss p * finrank ℂ D.Column *
          (t.card : ℝ) * log (p : ℝ) := by
      simpa only [Nat.cast_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hl'
          (mul_nonneg (Nat.cast_nonneg t.card) (log_natCast_nonneg p))
    calc
      exp (-((129 / D.logB) * D.loss p * finrank ℂ D.Column *
          (t.card : ℝ) * log (p : ℝ))) ≤
          exp (-(((l * t.card : ℕ) : ℝ) * log (p : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg hcost)
      _ = ((p : ℝ)⁻¹)^(l * t.card) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp0, inv_pow]
      _ ≤ ‖ιₚ B.det‖ := hval
  · intro ϑ hQ i
    simpa only [Nat.sub_self, pow_zero, one_smul] using hrows ϑ hQ i

end Data
