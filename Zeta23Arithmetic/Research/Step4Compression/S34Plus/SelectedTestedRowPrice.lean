import Zeta23Arithmetic.Research.Step4Compression.S34Plus.SelectedDiagonalPrice

/-!
R3-03: uniformly tested row depths and the literal selected-family index.

The exponent assigned to a row is fixed before every p-adic place and every
permitted multifold twist. A minimum such natural exponent exists because the
retained unmarked collision clearance applies to the actual selected carrier.
It is a rowwise prime-power minimum, not an optimal matrix-index assertion.

The nonuniform diagonal matrices below turn those actual row tests into one
global logarithmic price on the same family. The level Fourier preimage is
charged once; the existing identity receiver handles other eligible primes.
No affordable depth distribution or independent supplier is asserted here.

The physical-row clearance, hybrid scale, seesaw, unmarked collision bound and
level Fourier input retain Alpöge / Claude / Anthropic attribution and upstream
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.

Literal expectations were frozen before these bodies in commit
597632f53acd7da7b76d195491ae7e502369475b.
-/

noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common
variable {P : Parameters}

/-- Least all-place/all-twist natural prime-power depth of one actual row.
The witness is fixed before the local choices. This does not lower-bound the
cost of a matrix using several rows. -/
theorem selected_uniform_row_depth (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [Fact p.Prime] (hp : p ∈ D.nonsplitPrimes) (i : Fin w.n) :
    ∃ e : ℕ, e ≤ D.m48ProjectedClearance p ∧
      (∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^e • w.y i) ∈ integralForms ι) ∧
      (∀ j < e, ¬ (∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist),
        p.Coprime ϑ.levelNorm →
          D.Θ ϑ ((p : embValRing)^j • w.y i) ∈ integralForms ι)) := by
  have hclear : ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist),
      p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^D.m48ProjectedClearance p • w.y i)
          ∈ integralForms ι := by
    intro ι ϑ hQ
    exact D.m48_clear_projected_span ι hp (w.scale p) ϑ hQ w.t _
      (Submodule.subset_span (w.member i))
  have hex : ∃ e : ℕ, ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist),
      p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^e • w.y i) ∈ integralForms ι :=
    ⟨D.m48ProjectedClearance p, hclear⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hclear, Nat.find_spec hex,
    fun j hj => Nat.find_min hex hj⟩

/-- Actual nonuniform row tests give an explicit diagonal determinant and
its exact logarithmic cost, without a new row or translate choice. -/
theorem selected_tested_row_local_matrix (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [hp : Fact p.Prime] (ι : PadicPlace p) (ϑ : D.MFoldTwist)
    (e : Fin w.n → ℕ)
    (htest : ∀ i, D.Θ ϑ ((p : embValRing)^(e i) • w.y i) ∈ integralForms ι) :
    ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
      A.det = (p : embValRing)^(∑ i, e i) ∧
      exp (-((∑ i, e i : ℕ) : ℝ) * log (p : ℝ)) ≤ ‖ιₚ A.det‖ ∧
      ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι := by
  let b : Fin w.n → embValRing := fun i => (p : embValRing)^(e i)
  have hdet : (Matrix.diagonal b).det = (p : embValRing)^(∑ i, e i) := by
    simp only [Matrix.det_diagonal, b, Finset.prod_pow_eq_pow_sum]
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hnorm : exp (-((∑ i, e i : ℕ) : ℝ) * log (p : ℝ)) =
      ‖ιₚ ((p : embValRing)^(∑ i, e i))‖ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp0]
    simp [norm_p_eq_inv, inv_pow]
  refine ⟨Matrix.diagonal b, hdet, ?_, ?_⟩
  · rw [hdet]
    exact hnorm.le
  · intro i
    have hrow : (∑ j, Matrix.diagonal b i j • w.y j) = b i • w.y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Matrix.diagonal_apply_ne _ hj.symm]
      · simp
    rw [hrow]
    exact htest i

/-- The tested exponents precede every place and twist. This preserves one
selected family and gives one level charge plus the sum of the actual p-log
prices. The literal selected-index cap is a separate arithmetic obligation. -/
theorem selected_tested_row_index (D : Data P) (w : M48SelectedPrefix D)
    (e : ℕ → Fin w.n → ℕ)
    (htest : ∀ p [Fact p.Prime], p ∈ (m48ExceptionalPlaces D).erase D.N →
      ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ i, D.Θ ϑ ((p : embValRing)^(e p i) • w.y i) ∈ integralForms ι) :
    D.IndexLe w.y (selectedDiagonalLevelPrice D w +
      ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
        ((∑ i, e p i : ℕ) : ℝ) * log (p : ℝ)) := by
  classical
  let price (p : ℕ) : ℝ := ((∑ i, e p i : ℕ) : ℝ) * log (p : ℝ)
  have hprice (p : ℕ) : 0 ≤ price p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  have hN : D.N ∈ m48ExceptionalPlaces D := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self .., fun h => D.m48_level_not_nonsplit h.1⟩
  apply m48_selected_index_of_exceptional_places D w
    (fun p => if p = D.N then selectedDiagonalLevelPrice D w else price p)
  · intro p _
    by_cases h : p = D.N
    · simpa only [ite_eq_left h] using selected_diagonal_level_price_nonneg D w
    · simpa only [ite_eq_right h] using hprice p
  · rw [← Finset.sum_erase_add _ _ hN, ite_eq_left rfl]
    have hsum : (∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
        if p = D.N then selectedDiagonalLevelPrice D w else price p) =
        ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, price p :=
      Finset.sum_congr rfl fun _ hp => ite_eq_right (Finset.mem_erase.mp hp).1
    rw [hsum, add_comm]
  · intro p _ hp ι ϑ hQ
    by_cases h : p = D.N
    · subst p
      simpa only [ite_eq_left rfl, selectedDiagonalLevelPrice] using
        D.m48_level_projected_index ι (w.scale D.N) ϑ hQ w.t w.y w.member
    · have hE : p ∈ (m48ExceptionalPlaces D).erase D.N :=
        Finset.mem_erase.mpr ⟨h, hp⟩
      obtain ⟨A, _, hnorm, hrows⟩ :=
        selected_tested_row_local_matrix D w ι ϑ (e p) (htest p hE ι ϑ hQ)
      exact ⟨A, by simpa only [ite_eq_right h, price] using hnorm, hrows⟩

/-- The strict original short receiver consumes the literal cap on the
same rowwise certificate. No sign premise or positive dimension is added. -/
theorem selected_tested_row_exact_short (D : Data P) (w : M48SelectedPrefix D)
    (e : ℕ → Fin w.n → ℕ)
    (htest : ∀ p [Fact p.Prime], p ∈ (m48ExceptionalPlaces D).erase D.N →
      ∀ (ι : PadicPlace p) (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ i, D.Θ ϑ ((p : embValRing)^(e p i) • w.y i) ∈ integralForms ι)
    (hcap : selectedDiagonalLevelPrice D w +
      ∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
        ((∑ i, e p i : ℕ) : ℝ) * log (p : ℝ) ≤
          5 * D.rowDim * log (1+D.b^2) * D.budget) : ExactShort D :=
  m48_exact_short_of_selected_index D w hcap (selected_tested_row_index D w e htest)

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
