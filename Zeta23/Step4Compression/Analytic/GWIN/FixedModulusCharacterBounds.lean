module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

import Mathlib.Tactic.Ring

/-!
# Quantitative cancellation for fixed-modulus Dirichlet characters

The two bounds below concern actual nonprincipal Dirichlet characters. Complete
periods cancel, leaving a partial sum of norm at most the modulus. Discrete
summation by parts then controls the logarithmic phase by its total variation.
This is the elementary character-cancellation input in the small-frequency
branch of Koukoulopoulos, arXiv:1203.0596v3, Lemma 2.4. It does not assert the
Vinogradov--Korobov prime-number theorem in progressions.
-/

public section
noncomputable section

open Finset

namespace Zeta23.Step4Compression.Analytic.GWIN

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ i ∈ Finset.range N, f (i + 1) := by
  simpa only [Finset.Ico_add_one_right_eq_Icc, Nat.add_sub_cancel, Nat.add_comm]
    using Finset.sum_Ico_eq_sum_range f 1 (N + 1)

/-- A nonprincipal character has uniformly bounded partial sums, with the
explicit bound given by its positive modulus. -/
theorem nonprincipal_character_partial_sum_le
    (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖ ≤ (q : ℝ) := by
  classical
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hperiod_zero : (∑ n ∈ Finset.range q, χ (n : ZMod q)) = 0 := by
    calc
      _ = ∑ a : ZMod q, χ a := by
        refine Finset.sum_bij (fun n _ => (n : ZMod q)) (by simp) ?_ ?_ (by simp)
        · intro n hn m hm hnm
          have hval := congrArg ZMod.val hnm
          simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)] using hval
        · intro a _
          exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
      _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  let g : ℕ → ℂ := fun i => χ ((i + 1 : ℕ) : ZMod q)
  have hperiod : (∑ i ∈ Finset.range q, g i) = 0 := by
    have h := (Finset.sum_range_succ' (fun n => χ (n : ZMod q)) q).symm
    rw [Finset.sum_range_succ, hperiod_zero, ZMod.natCast_self] at h
    simpa [g] using h
  have hshift (i : ℕ) : g (q + i) = g i := by
    simp only [g, Nat.cast_add, ZMod.natCast_self, zero_add]
  have hbound : ∀ M : ℕ, ‖∑ i ∈ Finset.range M, g i‖ ≤ (q : ℝ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      by_cases hM : M < q
      · calc
          ‖∑ i ∈ Finset.range M, g i‖ ≤ ∑ i ∈ Finset.range M, ‖g i‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _i ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => χ.norm_le_one _
          _ = (M : ℝ) := by simp
          _ ≤ (q : ℝ) := Nat.cast_le.mpr hM.le
      · have hqM : q ≤ M := Nat.le_of_not_gt hM
        have hreduce : (∑ i ∈ Finset.range M, g i) =
            ∑ i ∈ Finset.range (M - q), g i := by
          conv_lhs => rw [← Nat.sub_add_cancel hqM, Nat.add_comm]
          rw [Finset.sum_range_add, hperiod, zero_add]
          exact Finset.sum_congr rfl fun i _ => hshift i
        rw [hreduce]
        exact ih (M - q) (Nat.sub_lt (hq.trans_le hqM) hq)
  rw [sum_Icc_one_eq_sum_range]
  exact hbound N

private lemma norm_unit_phase_sub_le (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) -
      Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  have hexp : Complex.exp (Complex.I * (u : ℂ)) =
      Complex.exp (Complex.I * (v : ℂ)) *
        Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = ‖Complex.exp (Complex.I * (v : ℂ)) *
        (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1)‖ := by
      rw [hexp, mul_sub, mul_one]
    _ = ‖Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1‖ := by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    _ ≤ |u - v| := by
      simpa only [Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v))

/-- An explicit finite logarithmic-twist bound, proved from cancellation of
the actual character and discrete summation by parts. -/
theorem nonprincipal_character_log_twist_le
    (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N,
      χ (n : ZMod q) *
        Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))‖ ≤
      (q : ℝ) * (1 + |t| * Real.log (N : ℝ)) := by
  classical
  let L : ℕ → ℝ := fun i => Real.log ((i + 1 : ℕ) : ℝ)
  let f : ℕ → ℂ := fun i => Complex.exp (Complex.I * ((t * L i : ℝ) : ℂ))
  let g : ℕ → ℂ := fun i => χ ((i + 1 : ℕ) : ZMod q)
  let G : ℕ → ℂ := fun m => ∑ i ∈ Finset.range m, g i
  have hG (m : ℕ) : ‖G m‖ ≤ (q : ℝ) := by
    simpa only [G, g, sum_Icc_one_eq_sum_range] using
      nonprincipal_character_partial_sum_le q hq χ hχ m
  have hf (i : ℕ) : ‖f i‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hL (i : ℕ) : L i ≤ L (i + 1) := by
    apply Real.log_le_log
    · exact Nat.cast_pos.mpr (Nat.succ_pos i)
    · exact Nat.cast_le.mpr (Nat.le_succ (i + 1))
  have hvariation (i : ℕ) :
      ‖f (i + 1) - f i‖ ≤ |t| * (L (i + 1) - L i) := by
    calc
      _ ≤ |t * L (i + 1) - t * L i| := norm_unit_phase_sub_le _ _
      _ = |t| * (L (i + 1) - L i) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hL i))]
  have hAbel : (∑ i ∈ Finset.range N, g i * f i) =
      f (N - 1) * G N -
        ∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * G (i + 1) := by
    simpa only [G, smul_eq_mul, mul_comm] using Finset.sum_range_by_parts f g N
  rw [sum_Icc_one_eq_sum_range]
  change ‖∑ i ∈ Finset.range N, g i * f i‖ ≤ _
  rw [hAbel]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ (q : ℝ) + ∑ i ∈ Finset.range (N - 1),
        ‖(f (i + 1) - f i) * G (i + 1)‖ := by
      apply add_le_add
      · rw [norm_mul, hf, one_mul]
        exact hG N
      · exact norm_sum_le _ _
    _ ≤ (q : ℝ) + ∑ i ∈ Finset.range (N - 1),
        (q : ℝ) * (|t| * (L (i + 1) - L i)) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ‖f (i + 1) - f i‖ * ‖G (i + 1)‖ := norm_mul _ _
        _ ≤ (|t| * (L (i + 1) - L i)) * (q : ℝ) :=
          mul_le_mul (hvariation i) (hG (i + 1)) (norm_nonneg _)
            (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hL i)))
        _ = _ := mul_comm _ _
    _ = (q : ℝ) * (1 + |t| * Real.log (N : ℝ)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub]
      simp only [L, Nat.sub_add_cancel hN, Nat.zero_add, Nat.cast_one,
        Real.log_one, sub_zero]
      ring

end Zeta23.Step4Compression.Analytic.GWIN
