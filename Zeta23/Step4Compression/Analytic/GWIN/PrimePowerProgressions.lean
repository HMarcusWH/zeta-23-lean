module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.ZMod.Basic
public import Zeta23.Step4Compression.Analytic.GWIN.FixedModulusDecay

/-! # Prime powers in an actual arithmetic progression

The fixed-modulus APVK target uses von Mangoldt weights on `Icc 1 (floor x)`.
Thorner--Zaman, arXiv:2108.10878v2, Corollary 1.4 instead supplies a prime-only
sum. This module discharges the arithmetic prime-power conversion between
those two exact sums. It does not assume or prove either published PNT theorem.

The finite correction is nonnegative and is bounded by the unrestricted
Chebyshev correction. Consequently its bound and eventual VK absorption are
uniform even in the modulus and residue class. No reduced-class hypothesis is
needed for this conversion. The deep prime-only progression estimate remains
a separate mathematical obligation.
-/

public section
noncomputable section

open Real Filter Finset ArithmeticFunction

namespace Zeta23.Step4Compression.Analytic.GWIN

/-- The literal von Mangoldt sum used by `FixedModulusAPVK`. -/
@[expose] def progressionPsi (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, if (n : ZMod q) = a then vonMangoldt n else 0

/-- The prime-only progression sum, on exactly the same finite interval. -/
@[expose] def progressionTheta (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊,
    if (n : ZMod q) = a ∧ Nat.Prime n then log (n : ℝ) else 0

/-- Removing the primes leaves precisely the actual nonprime von Mangoldt
terms in the selected residue class, with their original sign. -/
theorem progression_primePower_gap_eq (q : ℕ) (a : ZMod q) (x : ℝ) :
    progressionPsi q a x - progressionTheta q a x =
      ∑ n ∈ Icc 1 ⌊x⌋₊,
        if (n : ZMod q) = a ∧ ¬Nat.Prime n then vonMangoldt n else 0 := by
  classical
  unfold progressionPsi progressionTheta
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases ha : (n : ZMod q) = a
  · by_cases hp : Nat.Prime n
    · simp [ha, hp, vonMangoldt_apply_prime hp]
    · simp [ha, hp]
  · simp [ha]

/-- Every progression's prime-power correction is bounded by the unrestricted
one. The constant and domain are independent of both `q` and `a`. -/
theorem progression_primePower_gap_bounds (q : ℕ) (a : ZMod q) {x : ℝ}
    (hx : 1 ≤ x) :
    0 ≤ progressionPsi q a x - progressionTheta q a x ∧
      progressionPsi q a x - progressionTheta q a x ≤ 2 * sqrt x * log x := by
  classical
  rw [progression_primePower_gap_eq]
  constructor
  · apply sum_nonneg
    intro n _
    split_ifs
    · exact vonMangoldt_nonneg
    · exact le_rfl
  · calc
      (∑ n ∈ Icc 1 ⌊x⌋₊,
          if (n : ZMod q) = a ∧ ¬Nat.Prime n then vonMangoldt n else 0)
          ≤ ∑ n ∈ Icc 1 ⌊x⌋₊,
              if ¬Nat.Prime n then vonMangoldt n else 0 := by
        apply sum_le_sum
        intro n _
        by_cases hp : Nat.Prime n
        · simp [hp]
        · by_cases ha : (n : ZMod q) = a
          · simp [hp, ha]
          · simpa [hp, ha] using (vonMangoldt_nonneg (n := n))
      _ = Chebyshev.psi x - Chebyshev.theta x := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, sum_filter]
        have hI : Icc (1 : ℕ) ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
          ext n
          simp only [mem_Icc, mem_Ioc]
          omega
        rw [hI]
      _ ≤ 2 * sqrt x * log x := Chebyshev.psi_sub_theta_le hx

/-- The proven arithmetic correction fits the exact VK envelope. The eventual
threshold is chosen before *all* moduli and classes. This uses the already
integrated R2 real-analysis absorption theorem without changing its premise. -/
theorem progression_primePower_gap_vk {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ (q : ℕ) (a : ZMod q),
      |progressionPsi q a x - progressionTheta q a x| ≤
        x * exp (-c * ((log x) ^ (3 / 5 : ℝ) /
          (log (log x)) ^ (1 / 5 : ℝ))) := by
  have habsorb := fixed_power_log_absorption
    (C := 2) (c := c) (beta := (1 / 2 : ℝ)) (B := 1)
    (by norm_num) hc (by norm_num)
  filter_upwards [habsorb, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro q a
  obtain ⟨hnonneg, hbound⟩ := progression_primePower_gap_bounds q a hx1
  rw [abs_of_nonneg hnonneg]
  apply hbound.trans
  simpa only [sqrt_eq_rpow, rpow_one] using hx

end Zeta23.Step4Compression.Analytic.GWIN
