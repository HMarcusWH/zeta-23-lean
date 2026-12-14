import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite rounding payment in Rational Prime Height Comparison, RH2, §3.
The logarithmic correction is an explicit input from the real logarithm of the
chosen rational center. No bound on the centered prime field is assumed. -/

open scoped BigOperators

namespace Zeta23.Step4Compression.Native.DirectSampling

/-- On the actual integer cutoff, counting large integer divisors first or
counting the positive Möbius cofactors first gives the same discrete center. -/
theorem rh2_divisor_center_exchange (x y : ℝ) (hy : 0 < y) (hyx : y ≤ x) :
    (∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊x / (k : ℝ)⌋₊, (ArithmeticFunction.moebius n : ℝ)) =
    ∑ n ∈ Finset.Icc 1 ⌊x / y⌋₊, (ArithmeticFunction.moebius n : ℝ) *
      ((⌊x / (n : ℝ)⌋ : ℝ) - (⌊y⌋ : ℝ)) := by
  let K := Finset.Ioc ⌊y⌋₊ ⌊x⌋₊
  let S := Finset.Icc 1 ⌊x / y⌋₊
  have hx := hy.le.trans hyx
  have swap_bound (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
      n ≤ ⌊x / (k : ℝ)⌋₊ ↔ k ≤ ⌊x / (n : ℝ)⌋₊ := by
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [Nat.le_floor_iff (div_nonneg hx hkR.le), Nat.le_floor_iff (div_nonneg hx hnR.le),
      le_div_iff₀ hkR, le_div_iff₀ hnR, mul_comm (n : ℝ)]
  change (∑ k ∈ K, ∑ n ∈ Finset.Icc 1 ⌊x / (k : ℝ)⌋₊,
    (ArithmeticFunction.moebius n : ℝ)) = ∑ n ∈ S, (ArithmeticFunction.moebius n : ℝ) *
      ((⌊x / (n : ℝ)⌋ : ℝ) - (⌊y⌋ : ℝ))
  calc
    _ = ∑ k ∈ K, ∑ n ∈ S, if n ≤ ⌊x / (k : ℝ)⌋₊ then
          (ArithmeticFunction.moebius n : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hyk : y < (k : ℝ) := (Nat.floor_lt hy.le).mp (Finset.mem_Ioc.mp hk).1
      have hbound : ⌊x / (k : ℝ)⌋₊ ≤ ⌊x / y⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_left hx hy hyk.le)
      rw [← Finset.sum_filter]
      congr 1
      ext n
      simp only [S, Finset.mem_Icc, Finset.mem_filter]
      exact ⟨fun hn => ⟨⟨hn.1, hn.2.trans hbound⟩, hn.2⟩, fun hn => ⟨hn.1.1, hn.2⟩⟩
    _ = ∑ n ∈ S, ∑ k ∈ K, if n ≤ ⌊x / (k : ℝ)⌋₊ then
          (ArithmeticFunction.moebius n : ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnR1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
      have hnR : 0 < (n : ℝ) := zero_lt_one.trans_le hnR1
      have hy' : y ≤ x / (n : ℝ) := by
        have h := (Nat.le_floor_iff (div_nonneg hx hy.le)).mp (Finset.mem_Icc.mp hn).2
        rw [le_div_iff₀ hy] at h
        exact (le_div_iff₀ hnR).mpr (by rwa [mul_comm])
      have hbound : ⌊x / (n : ℝ)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (div_le_self hx hnR1)
      have hfilter : K.filter (fun k : ℕ => n ≤ ⌊x / (k : ℝ)⌋₊) =
          Finset.Ioc ⌊y⌋₊ ⌊x / (n : ℝ)⌋₊ := by
        ext k
        simp only [K, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · intro hk
          exact ⟨hk.1.1, (swap_bound n k hn1 (Nat.zero_le _ |>.trans_lt hk.1.1)).mp hk.2⟩
        · intro hk
          exact ⟨⟨hk.1, hk.2.trans hbound⟩,
            (swap_bound n k hn1 (Nat.zero_le _ |>.trans_lt hk.1)).mpr hk.2⟩
      rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc,
        Nat.cast_sub (Nat.floor_mono hy'), natCast_floor_eq_intCast_floor (hy.le.trans hy'),
        natCast_floor_eq_intCast_floor hy.le, mul_comm]

private theorem abs_floor_difference_error (u v : ℝ) :
    |((⌊u⌋ : ℝ) - (⌊v⌋ : ℝ)) - (u - v)| ≤ 1 := by
  have hu₀ := Int.floor_le u
  have hv₀ := Int.floor_le v
  have hu₁ := Int.lt_floor_add_one u
  have hv₁ := Int.lt_floor_add_one v
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The Möbius-weighted floor center costs at most one unit per cofactor. -/
theorem rh2_moebius_center_discretization (x y : ℝ) :
    let s := Finset.Icc 1 ⌊x / y⌋₊
    let J := ∑ n ∈ s, (ArithmeticFunction.moebius n : ℝ) *
      ((⌊x / (n : ℝ)⌋ : ℝ) - (⌊y⌋ : ℝ))
    let B := ∑ n ∈ s, (ArithmeticFunction.moebius n : ℝ) * (x / (n : ℝ) - y)
    |J - B| ≤ (⌊x / y⌋₊ : ℝ) := by
  dsimp only
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x / y⌋₊, |(ArithmeticFunction.moebius n : ℝ) *
        ((⌊x / (n : ℝ)⌋ : ℝ) - (⌊y⌋ : ℝ)) -
        (ArithmeticFunction.moebius n : ℝ) * (x / (n : ℝ) - y)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x / y⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      rw [← mul_sub, abs_mul, ← one_mul (1 : ℝ)]
      apply mul_le_mul
      · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      · exact abs_floor_difference_error (x / (n : ℝ)) y
      · exact abs_nonneg _
      · exact zero_le_one
    _ = _ := by simp [Nat.card_Icc]

/-- Any one-unit log approximation used for the rational center incurs the
explicit absolute error `|J| * |log q - 1|` in addition to floor rounding. -/
theorem rh2_log_center_error (x y logPrimeProduct q : ℝ) :
    let s := Finset.Icc 1 ⌊x / y⌋₊
    let J := ∑ n ∈ s, (ArithmeticFunction.moebius n : ℝ) *
      ((⌊x / (n : ℝ)⌋ : ℝ) - (⌊y⌋ : ℝ))
    let B := ∑ n ∈ s, (ArithmeticFunction.moebius n : ℝ) * (x / (n : ℝ) - y)
    |(logPrimeProduct - J * Real.log q) - (logPrimeProduct - B)| ≤
      (⌊x / y⌋₊ : ℝ) + |J| * |Real.log q - 1| := by
  dsimp only
  have h := rh2_moebius_center_discretization x y
  dsimp only at h
  generalize hJ : (∑ n ∈ Finset.Icc 1 ⌊x / y⌋₊, (ArithmeticFunction.moebius n : ℝ) *
    ((⌊x / (n : ℝ)⌋ : ℝ) - (⌊y⌋ : ℝ))) = J at h ⊢
  generalize hB : (∑ n ∈ Finset.Icc 1 ⌊x / y⌋₊, (ArithmeticFunction.moebius n : ℝ) *
    (x / (n : ℝ) - y)) = B at h ⊢
  calc
    _ = |(B - J) + J * (1 - Real.log q)| := by congr 1; ring
    _ ≤ |B - J| + |J * (1 - Real.log q)| := abs_add_le _ _
    _ = |J - B| + |J| * |Real.log q - 1| := by rw [abs_mul, abs_sub_comm B J, abs_sub_comm 1]
    _ ≤ _ := add_le_add_left h _

end Zeta23.Step4Compression.Native.DirectSampling
