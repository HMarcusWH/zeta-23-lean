import Zeta23Arithmetic.New.Columns.MarkedPrimeType
import Zeta23Arithmetic.New.Columns.SizeEstimates

/-!
Sharper cost of the actual marked source product at the retained jet cutoff.

The raw replicated sum is bounded before choosing the natural determinant
exponent supplied by HasType. Its cap is uniform in the p-adic place and the
marked set. The actual rational normalization and physical rows are unchanged.
Only the individual marked-operator type and the source scale bounds enter;
the old final product/index suppliers are not invoked.

Independent literal expectations were frozen before these bodies in
5bdf13d6e00af3718f0606117cad90ab8db8758b (raw cost and HasType) and
8c8debd9b1ab913b72bce6d4dea2c6fb11318b5d (level price and affordability).
Candidate source only; no compilation or proof qualification is claimed.
The retained B051/B052 specialist arithmetic and its dependency obligations
remain open under their own policy. Attribution: Levent Alpöge / Claude /
Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0.
-/

noncomputable section
open Finset Module Parameters Real
open scoped BigOperators

namespace Data

variable {P : Parameters}

/-- Three actual scale inequalities control the jet, rounding, and constant
terms separately. The ceiling contribution is retained explicitly. -/
private theorem m48_marked_tail_le (D : Data P) {p : ℕ} [Fact p.Prime]
    (hp : (p : ℝ) ≤ D.x₁) :
    (D.m : ℝ) * (D.f : ℝ) *
      (1 / D.x ^ 14 * (D.jetCeil p : ℝ) + D.x ^ 40) ≤
        (D.f : ℝ) * (D.a : ℝ) / (p : ℝ) := by
  let M : ℝ := D.m
  let F : ℝ := D.f
  let A : ℝ := D.a
  let r : ℝ := D.x ^ 14
  have hp0 : 0 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hA : 0 < A := by dsimp [A]; exact HasLogBound.pos D
  have hr : 0 < r := by dsimp [r]; positivity
  have hjet : 8 * M ^ 2 * F ≤ r := by
    dsimp [M, F, r]
    exact D.le_of_hasLogBound
  have hround : 4 * M * D.x₁ ≤ A * r := by
    dsimp [M, A, r]
    exact D.le_of_hasLogBound
  have herror : 4 * M * D.x₁ * D.x ^ 40 ≤ A := by
    dsimp [M, A]
    exact D.le_of_hasLogBound
  have h₁ : 2 * M ^ 2 * F / r ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ hr).mpr
    nlinarith only [hjet]
  have h₂ : M * (p : ℝ) / (A * r) ≤ (1 / 4 : ℝ) := by
    have h := (mul_le_mul_of_nonneg_left hp
      (show 0 ≤ 4 * M by positivity)).trans hround
    apply (div_le_iff₀ (mul_pos hA hr)).mpr
    nlinarith only [h]
  have h₃ : M * (p : ℝ) * D.x ^ 40 / A ≤ (1 / 4 : ℝ) := by
    have h := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (show 0 ≤ 4 * M by positivity))
      (show 0 ≤ D.x ^ 40 by positivity)).trans herror
    apply (div_le_iff₀ hA).mpr
    nlinarith only [h]
  have hj : (D.jetCeil p : ℝ) ≤ M * (2 * F * A / (p : ℝ)) + 1 := by
    dsimp [jetCeil, M, F, A]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hsum : 2 * M ^ 2 * F / r + M * (p : ℝ) / (A * r) +
      M * (p : ℝ) * D.x ^ 40 / A ≤ 1 := by
    linarith only [h₁, h₂, h₃]
  change M * F * (1 / r * (D.jetCeil p : ℝ) + D.x ^ 40) ≤
    F * A / (p : ℝ)
  calc
    M * F * (1 / r * (D.jetCeil p : ℝ) + D.x ^ 40) ≤
        M * F * (1 / r * (M * (2 * F * A / (p : ℝ)) + 1) + D.x ^ 40) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hj (by positivity)) _)
        (mul_nonneg hM hF)
    _ = (F * A / (p : ℝ)) *
        (2 * M ^ 2 * F / r + M * (p : ℝ) / (A * r) +
          M * (p : ℝ) * D.x ^ 40 / A) := by
      field_simp [hp0.ne', hA.ne', hr.ne']
      <;> ring
    _ ≤ (F * A / (p : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = F * A / (p : ℝ) := mul_one _

/-- The marked fibers are disjoint subsets of the actual tops. No abstract
source-dimension or physical-rank substitution is used in this count. -/
private theorem m48_mark_exponent_sum_le (D : Data P) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (Λ : Finset (FinPlace D.E)) :
    (∑ l ∈ Λ, (D.markExponent l : ℝ)) ≤ (D.a : ℝ) * (D.f : ℝ) := by
  classical
  have hcard : (∑ l ∈ Λ, #{τ ∈ D.tops | D.inducedPlace τ = l}) ≤ D.f := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Finset.card_le_univ _)
  calc
    (∑ l ∈ Λ, (D.markExponent l : ℝ)) =
        (D.a : ℝ) * ((∑ l ∈ Λ, #{τ ∈ D.tops | D.inducedPlace τ = l} : ℕ) : ℝ) := by
      simp [markExponent, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
    _ ≤ (D.a : ℝ) * (D.f : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-- The literal raw cost of the replicated marked source product is bounded
by a cap depending only on the arithmetic datum and the rational prime. -/
theorem m48_raw_marked_cost_le (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    ((List.replicate D.m Λ.attach.toList).flatten.map fun u =>
      (128 * (D.markExponent u.1 : ℝ) *
          (D.logB / ((D.m : ℝ) * (p : ℝ))) +
        1 / D.x ^ 14 * (D.jetCeil p : ℝ) + D.x ^ 40) *
          (finrank ℂ D.Column : ℝ)).sum ≤
      ((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ)) *
        (finrank ℂ D.Column : ℝ) := by
  classical
  let T : ℝ := 1 / D.x ^ 14 * (D.jetCeil p : ℝ) + D.x ^ 40
  let C : ℝ := finrank ℂ D.Column
  let S : ℝ := ∑ l ∈ Λ, (D.markExponent l : ℝ)
  have hp0 : 0 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hm0 : 0 < (D.m : ℝ) := HasLogBound.pos D
  have hell0 : 0 < D.logB := HasLogBound.pos D
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : S ≤ (D.a : ℝ) * (D.f : ℝ) := m48_mark_exponent_sum_le D Λ
  have hc : (Λ.card : ℝ) ≤ (D.f : ℝ) := by exact_mod_cast hΛ.card_le
  have htail : (D.m : ℝ) * (D.f : ℝ) * T ≤
      (D.f : ℝ) * (D.a : ℝ) / (p : ℝ) := m48_marked_tail_le D hΛ.nonsplit.1.le
  have hlist :
      ((List.replicate D.m Λ.attach.toList).flatten.map fun u =>
        (128 * (D.markExponent u.1 : ℝ) *
            (D.logB / ((D.m : ℝ) * (p : ℝ))) +
          1 / D.x ^ 14 * (D.jetCeil p : ℝ) + D.x ^ 40) * C).sum =
      (D.m : ℝ) * ∑ l ∈ Λ,
        (128 * (D.markExponent l : ℝ) *
            (D.logB / ((D.m : ℝ) * (p : ℝ))) +
          1 / D.x ^ 14 * (D.jetCeil p : ℝ) + D.x ^ 40) * C := by
    simp [nsmul_eq_mul]
  have hfinite :
      (∑ l ∈ Λ,
        (128 * (D.markExponent l : ℝ) *
            (D.logB / ((D.m : ℝ) * (p : ℝ))) +
          1 / D.x ^ 14 * (D.jetCeil p : ℝ) + D.x ^ 40) * C) =
      (128 * (D.logB / ((D.m : ℝ) * (p : ℝ))) * S + (Λ.card : ℝ) * T) * C := by
    calc
      _ = (∑ l ∈ Λ, (128 * (D.logB / ((D.m : ℝ) * (p : ℝ)))) *
          (D.markExponent l : ℝ) + T) * C := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l hl
        dsimp [T]
        ring
      _ = _ := by
        simp [S, Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul]
  have hprice :
      (128 * D.logB / (p : ℝ) * S + (D.m : ℝ) * (Λ.card : ℝ) * T) ≤
      (128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ) := by
    have hlead := mul_le_mul_of_nonneg_left hS
      (show 0 ≤ 128 * D.logB / (p : ℝ) by positivity)
    have hrest := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc hm0.le) hT).trans htail
    calc
      _ ≤ 128 * D.logB / (p : ℝ) * ((D.a : ℝ) * (D.f : ℝ)) +
          (D.f : ℝ) * (D.a : ℝ) / (p : ℝ) := add_le_add hlead hrest
      _ = _ := by ring
  change _ ≤ ((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ)) * C
  rw [hlist, hfinite]
  calc
    _ = (128 * D.logB / (p : ℝ) * S +
        (D.m : ℝ) * (Λ.card : ℝ) * T) * C := by
      field_simp [hm0.ne', hp0.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprice hC

/-- Preserve the actual product and its actual natural index exponent;
only the proved upper bound on the literal raw cost is sharpened. -/
theorem IsMarked.m48_sharpened_hasType (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    HasType (p : embValRing) (Data.integralColumns (D := D)) (D.jetCeil p)
      ((Λ.attach.toList.map hΛ.markOperator).prod ^ D.m)
      (((128 * D.logB + 1) * (D.f : ℝ) * (D.a : ℝ) / (p : ℝ)) *
        (finrank ℂ D.Column : ℝ)) := by
  have htype := HasType.prod
    (List.replicate D.m Λ.attach.toList).flatten
    (fun u _ => hΛ.hasType_markOperator (D.jetCeil p) u.2)
  have hop : (((List.replicate D.m Λ.attach.toList).flatten.map
      hΛ.markOperator).prod) =
      (Λ.attach.toList.map hΛ.markOperator).prod ^ D.m := by
    simp
  rw [hop] at htype
  refine ⟨htype.1, ?_⟩
  obtain ⟨r, hr, hindex⟩ := htype.2
  exact ⟨r, hr.trans (m48_raw_marked_cost_le D hΛ), hindex⟩

/-- The actual level is charged once. Its logarithmic loss is small on the
same datum, using the retained level window and the original m interval. -/
theorem m48_level_price_le (D : Data P) :
    D.allowedLoss D.N * Real.log (D.N : ℝ) ≤
      (480 / D.logB ^ 2) * D.budget := by
  have hN : D.N ∉ D.nonsplitPrimes := fun h =>
    (Finset.mem_filter.mp h).2.2 (P.chiK_eq_one_of_modEq_one D.N_modEq_one)
  have hell0 : 0 < D.logB := HasLogBound.pos D
  have ha : D.x * D.b ≤ (D.a : ℝ) := by
    change D.x * D.b ≤ (D.roundUp (D.x * D.b) : ℝ)
    exact (D.roundUp_mem_Icc (F := D.x * D.b)).1
  have hexp : (Real.exp (D.logX / 2)) ^ 2 = D.x := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hm2 : (D.m : ℝ) ^ 2 ≤ 4 * D.x := by
    calc
      (D.m : ℝ) ^ 2 ≤ (2 * Real.exp (D.logX / 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) D.m_mem.2 2
      _ = 4 * D.x := by rw [mul_pow, hexp]; norm_num
  simp only [allowedLoss, if_neg hN, if_pos rfl]
  calc
    (4 * (D.m : ℝ) * (D.f : ℝ) * D.b) * Real.log (D.N : ℝ) ≤
        (4 * (D.m : ℝ) * (D.f : ℝ) * D.b) * (30 * (D.m : ℝ) * D.logB) :=
      mul_le_mul_of_nonneg_left D.log_N_mem_Icc.2 (by positivity)
    _ = (120 * (D.f : ℝ) * D.b * D.logB) * (D.m : ℝ) ^ 2 := by ring
    _ ≤ (120 * (D.f : ℝ) * D.b * D.logB) * (4 * D.x) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    _ = (480 * (D.f : ℝ) * D.logB) * (D.x * D.b) := by ring
    _ ≤ (480 * (D.f : ℝ) * D.logB) * (D.a : ℝ) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = (480 / D.logB ^ 2) * D.budget := by
      dsimp [budget]
      field_simp [hell0.ne']
      <;> ring

/-- The explicit improved source-plus-level coefficient fits the original
unit budget. This is a numerical statement about every admissible datum. -/
theorem m48_cost_ratio_affordable (D : Data P) :
    128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2) ≤ 1 := by
  have hell : 64 ≤ D.logB := D.le_of_hasLogBound
  have hell0 : 0 < D.logB := by linarith
  have heq : 128 / (3 * D.logB) + 1441 / (3 * D.logB ^ 2) =
      (128 * D.logB + 1441) / (3 * D.logB ^ 2) := by
    field_simp [hell0.ne']
    <;> ring
  rw [heq]
  apply (div_le_iff₀ (by positivity : 0 < 3 * D.logB ^ 2)).mpr
  have hprod := mul_nonneg hell0.le (sub_nonneg.mpr hell)
  nlinarith only [hell, hprod]

end Data
