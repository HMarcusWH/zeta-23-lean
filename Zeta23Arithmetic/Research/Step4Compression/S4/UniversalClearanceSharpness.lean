import Zeta23.Step4Compression.Common.PivotDeterminantPrice

/-!
# Sharp determinant cost from coordinate clearance depths

This module isolates a limitation of the universal-clearance construction.
For the coordinate lattice `N = ∏ j, pi ^ depth j * O` inside `O^I`, a matrix
clears the coordinate basis into `N` exactly when every entry of its `j`th
column is divisible by `pi ^ depth j`. The optimum determinant price is the
sum of these depths, even when the clearing matrix is arbitrary and
non-diagonal. A rank bound and a uniform annihilator alone therefore do not
force a smaller price. Empty families and zero depths are included.

The statements below do not identify any actual projected-row lattice with
this model, and do not lower-bound its optimum index. In particular, they
do not falsify `M48Normalization` or supply its independent finite-place
bound. The depth-layer identity concerns a finite list of natural numbers;
it makes no discrete-valuation or finite-module-length claim about
`embValRing`.

The sole project import reuses the canonical generic determinant-price
support. No attributed final arithmetic supplier or terminal is invoked.
-/

noncomputable section
open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.S4.UniversalClearanceSharpness

/-- Columnwise divisibility forces the product to divide the determinant.
There is no restriction on the off-diagonal entries or on singularity. -/
theorem column_factors_dvd_det {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I]
    (b : I → O) (A : Matrix I I O) (h : ∀ i j, b j ∣ A i j) :
    (∏ j, b j) ∣ A.det := by
  classical
  choose C hC using h
  have hA : A = Matrix.of (fun i j => b j * C i j) := by
    ext i j
    exact hC i j
  rw [hA]
  exact ⟨(Matrix.of C).det, Matrix.det_mul_row b (Matrix.of C)⟩

/-- The exact best logarithmic price for coordinate clearance depths.
The forward direction applies to every clearing matrix. The reverse
direction uses the diagonal matrix and attains the stated cost. The
integral-ring norm bound and the normalization of `pi` are explicit;
neither a discrete valuation ring nor Smith normal form is assumed. -/
theorem column_depth_budget_iff {O I F : Type*} [CommRing O] [Fintype I]
    [DecidableEq I] [NormedField F] (sigma : O →+* F) (pi : O) (ell : ℝ)
    (hO : ∀ a : O, ‖sigma a‖ ≤ 1) (hpi : ‖sigma pi‖ = Real.exp (-ell))
    (depth : I → ℕ) (B : ℝ) :
    (∃ A : Matrix I I O, (∀ i j, pi ^ depth j ∣ A i j) ∧
      Real.exp (-B) ≤ ‖sigma A.det‖) ↔
      ((∑ j, depth j : ℕ) : ℝ) * ell ≤ B := by
  classical
  have hp : ‖sigma (pi ^ (∑ j, depth j))‖ =
      Real.exp (-(((∑ j, depth j : ℕ) : ℝ) * ell)) :=
    Zeta23.Step4Compression.Common.norm_map_pow_eq_exp_price sigma pi ell hpi _
  constructor
  · rintro ⟨A, hclear, hprice⟩
    have hd : pi ^ (∑ j, depth j) ∣ A.det := by
      simpa only [Finset.prod_pow_eq_pow_sum] using
        column_factors_dvd_det (fun j => pi ^ depth j) A hclear
    obtain ⟨c, hc⟩ := hd
    have hupper : ‖sigma A.det‖ ≤
        Real.exp (-(((∑ j, depth j : ℕ) : ℝ) * ell)) := by
      rw [hc, map_mul, norm_mul]
      calc
        ‖sigma (pi ^ (∑ j, depth j))‖ * ‖sigma c‖ ≤
            ‖sigma (pi ^ (∑ j, depth j))‖ * 1 :=
          mul_le_mul_of_nonneg_left (hO c) (norm_nonneg _)
        _ = _ := by rw [mul_one, hp]
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp (hprice.trans hupper))
  · intro hbudget
    refine ⟨Matrix.diagonal (fun j => pi ^ depth j), ?_, ?_⟩
    · intro i j
      by_cases hij : i = j
      · subst j
        simpa using (dvd_refl (pi ^ depth i))
      · simp [Matrix.diagonal_apply_ne _ hij]
    · rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, hp]
      exact Real.exp_le_exp.mpr (neg_le_neg hbudget)

/-- A finite depth profile is charged once at each occupied layer.
This is finite double-counting, with no module-length interpretation
assumed. In particular, uniform depth `H` has total cost `H * |I|`. -/
theorem depth_sum_eq_layer_counts {I : Type*} [Fintype I] [DecidableEq I]
    (depth : I → ℕ) (H : ℕ) (hH : ∀ j, depth j ≤ H) :
    (∑ j, depth j) =
      ∑ k ∈ Finset.range H, (Finset.univ.filter (fun j => k < depth j)).card := by
  classical
  have hfilter (j : I) :
      (Finset.range H).filter (fun k => k < depth j) = Finset.range (depth j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun hk => ⟨lt_of_lt_of_le hk (hH j), hk⟩⟩
  have hcount (j : I) :
      (∑ k ∈ Finset.range H, if k < depth j then (1 : ℕ) else 0) = depth j := by
    rw [← Finset.sum_filter]
    simp [hfilter j]
  calc
    (∑ j, depth j) =
        ∑ j, ∑ k ∈ Finset.range H, if k < depth j then (1 : ℕ) else 0 := by
      exact Finset.sum_congr rfl (fun j _ => (hcount j).symm)
    _ = ∑ k ∈ Finset.range H, ∑ j, if k < depth j then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = _ := by simp

end Zeta23Arithmetic.Research.Step4Compression.S4.UniversalClearanceSharpness
