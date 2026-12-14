import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance

/-!
Actual selected-family diagonal clearance at the fixed hybrid rational scale.

The nonlevel matrices below use the unmarked collision clearance on the actual
selected rows, with all p-adic places and all permitted multifold twists. Their
logarithmic determinant price is measured exactly. The level Fourier preimage
is charged once, and the same family is integral at every remaining prime.

This gives an unconditional explicit price for an admissible selected family;
it does not assert that this price fits `M48SelectedIndexSupply`. The companion
selected-family obstruction compares this particular construction with the
frozen cap. It does not lower-bound the optimum over other clearing matrices.

The physical-row integrality, unmarked collision estimate, seesaw, and retained
level Fourier input preserve their Alpöge / Claude / Anthropic attribution.
-/

noncomputable section
open Finset Module Parameters Real LevelPlaces.LevelForm
open scoped BigOperators Classical

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Parameters}

/-- Exact logarithmic determinant price of clearing every selected row by the
same local prime power. The scale and selected rows have already been fixed. -/
def selectedDiagonalPrimePrice (D : Data P) (w : M48SelectedPrefix D) (p : ℕ) : ℝ :=
  (w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p

/-- The retained level Fourier preimage charge, paid only at the level prime. -/
def selectedDiagonalLevelPrice (D : Data P) (w : M48SelectedPrefix D) : ℝ :=
  (w.t.card : ℝ) * (finrank ℂ D.Column : ℝ) * (D.allowedLoss D.N * log D.N)

/-- One level charge plus the actual selected-family diagonal determinant
prices at the other exceptional primes. -/
def selectedDiagonalPrice (D : Data P) (w : M48SelectedPrefix D) : ℝ :=
  selectedDiagonalLevelPrice D w +
    ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, selectedDiagonalPrimePrice D w p

theorem selected_diagonal_prime_price_nonneg (D : Data P) (w : M48SelectedPrefix D)
    (p : ℕ) : 0 ≤ selectedDiagonalPrimePrice D w p :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_natCast_nonneg p)

theorem selected_diagonal_level_price_nonneg (D : Data P) (w : M48SelectedPrefix D) :
    0 ≤ selectedDiagonalLevelPrice D w := by
  have hloss : 0 ≤ D.allowedLoss D.N := by
    rw [Data.allowedLoss, ite_eq_right D.m48_level_not_nonsplit, ite_eq_left rfl]
    have hf : 1 ≤ D.m * D.f * D.b := D.le_of_hasLogBound
    linarith
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg hloss (Real.log_natCast_nonneg D.N))

/-- A single exceptional nonlevel diagonal price is part of the total price;
the level contribution and every other summand are nonnegative. -/
theorem selected_diagonal_prime_price_le_total (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} (hp : p ∈ (m48ExceptionalPlaces D).erase D.N) :
    selectedDiagonalPrimePrice D w p ≤ selectedDiagonalPrice D w := by
  have hs := Finset.single_le_sum
    (fun q (_ : q ∈ (m48ExceptionalPlaces D).erase D.N) =>
      selected_diagonal_prime_price_nonneg D w q) hp
  exact hs.trans (le_add_of_nonneg_left (selected_diagonal_level_price_nonneg D w))

/-- Exact place-normalized determinant price. In particular, the factor
`log p` cannot be omitted when converting the prime-power determinant. -/
theorem selected_diagonal_determinant_norm (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [hp : Fact p.Prime] (ι : PadicPlace p)
    (A : Matrix (Fin w.n) (Fin w.n) embValRing)
    (hdet : A.det = (p : embValRing) ^ (D.m48ProjectedClearance p * w.n)) :
    ‖ιₚ A.det‖ = exp (-selectedDiagonalPrimePrice D w p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hlog : log (((p : ℝ)⁻¹) ^ (D.m48ProjectedClearance p * w.n)) =
      -selectedDiagonalPrimePrice D w p := by
    rw [Real.log_pow, Real.log_inv]
    unfold selectedDiagonalPrimePrice
    push_cast
    ring
  calc
    ‖ιₚ A.det‖ = ((p : ℝ)⁻¹) ^ (D.m48ProjectedClearance p * w.n) := by
      simp [hdet, norm_p_eq_inv]
    _ = exp (log (((p : ℝ)⁻¹) ^ (D.m48ProjectedClearance p * w.n))) :=
      (Real.exp_log (pow_pos (inv_pos.mpr hp0) _)).symm
    _ = exp (-selectedDiagonalPrimePrice D w p) := congrArg exp hlog

/-- A concrete diagonal matrix clears all actual selected rows at a nonsplit
prime. No selected-row valuation test or independence premise is added. -/
theorem selected_diagonal_local_matrix (D : Data P) (w : M48SelectedPrefix D)
    {p : ℕ} [Fact p.Prime] (hp : p ∈ D.nonsplitPrimes)
    (ι : PadicPlace p) (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) :
    ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
      A.det = (p : embValRing) ^ (D.m48ProjectedClearance p * w.n) ∧
      exp (-((w.n : ℝ) * (D.m48ProjectedClearance p : ℝ) * log p)) ≤ ‖ιₚ A.det‖ ∧
      ∀ i, D.Θ ϑ (∑ j, A i j • w.y j) ∈ integralForms ι := by
  obtain ⟨A, hdet, hrows⟩ :=
    D.m48_projected_family_matrix ι hp (w.scale p) ϑ hQ w.t w.y w.member
  exact ⟨A, hdet, (selected_diagonal_determinant_norm D w ι A hdet).ge, hrows⟩

/-- The actual same-family global index, with exactly one level charge and
the measured diagonal prices at the remaining exceptional primes. This is
an explicit partial arithmetic bound, with no strict-cap affordability claim. -/
theorem selected_diagonal_index (D : Data P) (w : M48SelectedPrefix D) :
    D.IndexLe w.y (selectedDiagonalPrice D w) := by
  classical
  have hN : D.N ∈ m48ExceptionalPlaces D := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self .., fun h => D.m48_level_not_nonsplit h.1⟩
  apply m48_selected_index_of_exceptional_places D w
    (fun p => if p = D.N then selectedDiagonalLevelPrice D w else selectedDiagonalPrimePrice D w p)
  · intro p _
    by_cases h : p = D.N
    · simpa only [ite_eq_left h] using selected_diagonal_level_price_nonneg D w
    · simpa only [ite_eq_right h] using selected_diagonal_prime_price_nonneg D w p
  · unfold selectedDiagonalPrice
    rw [← Finset.sum_erase_add _ _ hN, ite_eq_left rfl]
    have hsum : (∑ p ∈ (m48ExceptionalPlaces D).erase D.N,
        if p = D.N then selectedDiagonalLevelPrice D w else selectedDiagonalPrimePrice D w p) =
        ∑ p ∈ (m48ExceptionalPlaces D).erase D.N, selectedDiagonalPrimePrice D w p :=
      Finset.sum_congr rfl fun _ hp => ite_eq_right (Finset.mem_erase.mp hp).1
    rw [hsum, add_comm]
  · intro p _ hp ι ϑ hQ
    by_cases h : p = D.N
    · subst p
      simpa only [ite_eq_left rfl, selectedDiagonalLevelPrice] using
        D.m48_level_projected_index ι (w.scale D.N) ϑ hQ w.t w.y w.member
    · have hsmall : p ∈ D.nonsplitPrimes := by
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp hp).1 with hlevel | hserved
        · exact (h hlevel).elim
        · exact (Finset.mem_filter.mp hserved).1
      obtain ⟨A, _, hprice, hrows⟩ := selected_diagonal_local_matrix D w hsmall ι ϑ hQ
      exact ⟨A, by simpa only [ite_eq_right h, selectedDiagonalPrimePrice] using hprice, hrows⟩

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
