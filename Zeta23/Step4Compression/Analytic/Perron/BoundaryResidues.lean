import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Absolute convergence in a smoothed explicit formula permits the boundary
exponent itself. The index may enumerate zeros with multiplicity or collect
the signed residues of several characters. -/

namespace Zeta23.Step4Compression.Analytic.Perron

open Filter

/-- Finite Perron weight, with the exact floor cutoff. The endpoint term
vanishes when x is an integer. -/
theorem smoothed_kernel_sum (w : ℕ → ℝ) (x : ℝ) (hx : 0 < x) :
    (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, w k / k) -
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, w k / k * k) / x =
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, w k * (1 / (k : ℝ) - 1 / x) := by
  simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  field_simp [hx.ne', hkpos.ne']

/-- A shifted contour and an absolutely summable family of residues give
uniform decay at the closed right edge. The formula, sum of norms and shifted
line estimate are the analytic inputs. The bound also applies to a zero
exactly on the edge. -/
theorem boundary_bound_of_residues {ι : Type*} (ρ a : ι → ℂ)
    {θ b C x : ℝ} (hx : 1 ≤ x) (hb : b ≤ θ) (hC : 0 ≤ C)
    (hzeros : ∀ i, (ρ i).re ≤ θ) (hsum : Summable fun i => ‖a i‖)
    {R V : ℂ} (hformula : R = V + ∑' i, a i * (x : ℂ) ^ (ρ i - 1))
    (hline : ‖V‖ ≤ C * x ^ (b - 1)) :
    ‖R‖ ≤ (C + ∑' i, ‖a i‖) * x ^ (θ - 1) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hterms (i : ι) :
      ‖a i * (x : ℂ) ^ (ρ i - 1)‖ ≤ ‖a i‖ * x ^ (θ - 1) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le hx
    simpa using sub_le_sub_right (hzeros i) 1
  have hseries := tsum_of_norm_bounded (hsum.hasSum.mul_right (x ^ (θ - 1))) hterms
  have hv := hline.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_right hb 1)) hC)
  rw [hformula, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hv hseries)

/-- Specialize the residue estimate to the 7/8 zero strip and the 1/16 line. -/
theorem eighth_bound_of_centered_formula {ι : Type*}
    (R : ℝ → ℝ) (ρ mult : ι → ℂ) (V : ℝ → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hzeros : ∀ i, (ρ i).re ≤ 7/8)
    (hsum : Summable fun i => ‖mult i / (ρ i * (ρ i - 1))‖)
    (hline : ∀ᶠ x : ℝ in atTop, ‖V x‖ ≤ C * x ^ ((1 : ℝ)/16 - 1))
    (hformula : ∀ᶠ x : ℝ in atTop, (R x : ℂ) = V x +
      ∑' i, (mult i / (ρ i * (ρ i - 1))) * (x : ℂ) ^ (ρ i - 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, |R x| ≤ K * x ^ (-(1:ℝ)/8) := by
  let a := fun i => mult i / (ρ i * (ρ i - 1))
  let K := C + ∑' i, ‖a i‖
  have hmass : 0 ≤ ∑' i, ‖a i‖ := tsum_nonneg fun i => norm_nonneg (a i)
  refine ⟨K+1, by dsimp only [K]; linarith, ?_⟩
  filter_upwards [hline, hformula, eventually_ge_atTop (1:ℝ)] with x hv he hx
  have h := boundary_bound_of_residues ρ a hx (by norm_num : (1:ℝ)/16 ≤ 7/8)
    hC hzeros hsum he hv
  rw [Complex.norm_real, Real.norm_eq_abs, show (7/8-1:ℝ) = -1/8 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith)
    (Real.rpow_nonneg (by linarith) _))

end Zeta23.Step4Compression.Analytic.Perron
