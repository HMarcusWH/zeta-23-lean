module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.ZMod.Basic
public import Zeta23.Step4Compression.Analytic.GWIN.FixedModulusDecay

/-! # The exact prime-power correction in one residue class

The progression count in `FixedModulusAPVK` uses von Mangoldt weights on
`Finset.Icc 1 (floor x)`. A prime-only Chebyshev estimate, such as the estimate
in Thorner--Zaman, *Refinements to the prime number theorem for arithmetic
progressions*, arXiv:2108.10878v2, Corollary 1.4, therefore needs this correction.

The correction is a nonnegative sub-sum of the global higher-prime-power sum.
It is at most `2 * sqrt x * log x`, uniformly in every modulus and residue
class, including nonunits. The final theorem absorbs that actual arithmetic
sum into the exact VK envelope, using the existing strict-power estimate.
No prime-number-theorem estimate is assumed or proved in this module.
-/

public section
noncomputable section
open Real Filter Finset
open ArithmeticFunction

namespace Zeta23.Step4Compression.Analytic.GWIN

/-- The literal von Mangoldt progression count used by `FixedModulusAPVK`. -/
@[expose] def residuePsi (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    if (n : ZMod q) = a then vonMangoldt n else 0

/-- The prime-only progression count, on the same closed integer interval. -/
@[expose] def residueTheta (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    if n.Prime ∧ (n : ZMod q) = a then Real.log n else 0

/-- The difference consists precisely of the nonprime von Mangoldt terms in
the same residue class. -/
theorem residue_psi_sub_theta_eq_sum_nonprime (q : ℕ) (a : ZMod q) (x : ℝ) :
    residuePsi q a x - residueTheta q a x =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if ¬n.Prime ∧ (n : ZMod q) = a then vonMangoldt n else 0 := by
  classical
  rw [residuePsi, residueTheta, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime <;> by_cases ha : (n : ZMod q) = a <;>
    simp [hp, ha, vonMangoldt_apply_prime]

/-- Removing the higher prime powers cannot increase the progression count. -/
theorem residue_psi_sub_theta_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) :
    0 ≤ residuePsi q a x - residueTheta q a x := by
  classical
  rw [residue_psi_sub_theta_eq_sum_nonprime]
  exact sum_nonneg fun _ _ => by split_ifs <;> simp

/-- The exact arithmetic correction in any residue class is bounded by the
global higher-prime-power correction. No positivity or unit hypothesis on the
modulus or residue class is required. -/
theorem residue_psi_sub_theta_le (q : ℕ) (a : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    residuePsi q a x - residueTheta q a x ≤ 2 * Real.sqrt x * Real.log x := by
  classical
  have interval : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  calc
    residuePsi q a x - residueTheta q a x =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          if ¬n.Prime ∧ (n : ZMod q) = a then vonMangoldt n else 0 :=
      residue_psi_sub_theta_eq_sum_nonprime q a x
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        if ¬n.Prime then vonMangoldt n else 0 := by
      apply sum_le_sum
      intro n _
      by_cases hp : n.Prime <;> by_cases ha : (n : ZMod q) = a <;> simp [hp, ha]
    _ = Chebyshev.psi x - Chebyshev.theta x := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter, ← interval]
    _ ≤ 2 * Real.sqrt x * Real.log x :=
      Chebyshev.psi_sub_theta_le hx

/-- The actual prime-power correction is eventually at most the exact VK
envelope. The threshold is chosen before all moduli and all residue classes. -/
theorem residue_prime_power_absorption {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, ∀ a : ZMod q,
      |residuePsi q a x - residueTheta q a x| ≤
        x * exp (-c * ((log x) ^ (3 / 5 : ℝ) /
          (log (log x)) ^ (1 / 5 : ℝ))) := by
  have absorbed := fixed_power_log_absorption
    (C := 2) (c := c) (beta := (1 / 2 : ℝ)) (B := 1)
    (by norm_num) hc (by norm_num)
  filter_upwards [absorbed, eventually_ge_atTop (1 : ℝ)] with x hbound hx
  intro q a
  rw [abs_of_nonneg (residue_psi_sub_theta_nonneg q a x)]
  exact (residue_psi_sub_theta_le q a hx).trans
    (by simpa only [Real.sqrt_eq_rpow, Real.rpow_one] using hbound)

end Zeta23.Step4Compression.Analytic.GWIN
