import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar support for ST27, §§4–5, from the retained-scale argument in
`RH_Original_Scale_Height_Supplier_and_Selector_Bypass_2026-12-02.md`.

Both fixed-function log-power estimates and the normalized first-scale
receipt are hypotheses. The functions, constants, and exponents are fixed
before the `atTop` witnesses. The actual arithmetic adapter must supply
these hypotheses for the original data.
-/

open Filter

namespace Zeta23.Step4Compression.Analytic.GWIN

/-- A log-power bound becomes a power bound at any sufficiently high
second scale. The eventual threshold is uniform in the second scale. -/
theorem retained_scale_remainder_bound
    (R : ℝ → ℝ) (δ k C : ℝ) (N : ℕ)
    (hδ : 0 < δ) (hkN : k ≤ δ * N) (hC : 0 ≤ C)
    (hLogBound : ∀ᶠ u : ℝ in atTop, |R (Real.exp u)| ≤ C / u ^ N) :
    ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, x ^ δ ≤ u →
      |R (Real.exp u)| ≤ C * x ^ (-k) := by
  obtain ⟨L, hL⟩ := eventually_atTop.1 hLogBound
  have hScale : Tendsto (fun x : ℝ => x ^ δ) atTop atTop := tendsto_rpow_atTop hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ), hScale.eventually (eventually_ge_atTop L)]
    with x hx hxL u hu
  have hxPos : 0 < x := zero_lt_one.trans_le hx
  have hPower : x ^ k ≤ u ^ N := calc
    x ^ k ≤ x ^ (δ * N) := Real.rpow_le_rpow_of_exponent_le hx hkN
    _ = (x ^ δ) ^ N := by rw [Real.rpow_mul hxPos.le, Real.rpow_natCast]
    _ ≤ u ^ N := pow_le_pow_left₀ (Real.rpow_nonneg hxPos.le _) hu N
  calc
    |R (Real.exp u)| ≤ C / u ^ N := hL u (hxL.trans hu)
    _ ≤ C / x ^ k := div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hxPos _) hPower
    _ = C * x ^ (-k) := by rw [Real.rpow_neg hxPos.le, div_eq_mul_inv]

/-- Pay the second-scale correction uniformly under a polynomial bound on
the coefficient. The fixed constants in the log-power estimates are
absorbed by one extra power of the first scale. -/
theorem retained_scale_signed_correction_bound
    (R S : ℝ → ℝ) (δ b K : ℝ) (hδ : 0 < δ) (hb : 0 ≤ b)
    (hR : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ u : ℝ in atTop, |R (Real.exp u)| ≤ C / u ^ N)
    (hS : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ u : ℝ in atTop, |S (Real.exp u)| ≤ C / u ^ N) :
    ∀ᶠ x : ℝ in atTop, ∀ (u A : ℝ), x ^ δ ≤ u → |A| ≤ x ^ b →
      |R (Real.exp u) - A * S (Real.exp u)| ≤ x ^ (-K) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((K + b + 1) / δ)
  have hN' : K + b + 1 ≤ δ * N := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hN
  obtain ⟨C, hC, hRN⟩ := hR N
  obtain ⟨D, hD, hSN⟩ := hS N
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C + D),
    retained_scale_remainder_bound R δ (K + b + 1) C N hδ hN' hC hRN,
    retained_scale_remainder_bound S δ (K + b + 1) D N hδ hN' hD hSN]
    with x hx hConstants hRx hSx u A hu hA
  have hxPos : 0 < x := zero_lt_one.trans_le hx
  have hCoeff : C + D * x ^ b ≤ (C + D) * x ^ b := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hC (Real.one_le_rpow hx hb)) le_rfl
  calc
    |R (Real.exp u) - A * S (Real.exp u)|
        ≤ |R (Real.exp u)| + |A| * |S (Real.exp u)| := by
      rw [← abs_mul]
      exact abs_sub _ _
    _ ≤ C * x ^ (-(K + b + 1)) + x ^ b * (D * x ^ (-(K + b + 1))) :=
      add_le_add (hRx u hu) (mul_le_mul hA (hSx u hu) (abs_nonneg _) (Real.rpow_nonneg hxPos.le _))
    _ = (C + D * x ^ b) * x ^ (-(K + b + 1)) := by ring
    _ ≤ (x * x ^ b) * x ^ (-(K + b + 1)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hxPos.le _)
      exact hCoeff.trans (mul_le_mul_of_nonneg_right hConstants (Real.rpow_nonneg hxPos.le _))
    _ = (x ^ (1 : ℝ) * x ^ b) * x ^ (-(K + b + 1)) := by rw [Real.rpow_one]
    _ = x ^ (-K) := by
      rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]
      congr 1
      ring

/-- Combine the second-scale payment with an eventual one-sided receipt
at the original scale. Strict exponent slack absorbs the fixed cost. -/
theorem retained_scale_one_sided_upper
    (R S : ℝ → ℝ) (δ b p q C : ℝ) (hδ : 0 < δ) (hb : 0 ≤ b)
    (hpq : p < q) (_hC : 0 ≤ C)
    (hR : ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ u : ℝ in atTop, |R (Real.exp u)| ≤ M / u ^ N)
    (hS : ∀ N : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ u : ℝ in atTop, |S (Real.exp u)| ≤ M / u ^ N)
    (hReceipt : ∀ᶠ x : ℝ in atTop, ∃ u A : ℝ, x ^ δ ≤ u ∧ |A| ≤ x ^ b ∧
      R x - R (Real.exp u) + A * S (Real.exp u) ≤ C * x ^ p) :
    ∀ᶠ x : ℝ in atTop, R x ≤ x ^ q := by
  have hAbsorb : Tendsto (fun x : ℝ => x ^ (q - p)) atTop atTop :=
    tendsto_rpow_atTop (sub_pos.mpr hpq)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hReceipt,
    retained_scale_signed_correction_bound R S δ b (-p) hδ hb hR hS,
    hAbsorb.eventually (eventually_ge_atTop (C + 1))]
    with x hx hxReceipt hCorrection hxAbsorb
  obtain ⟨u, A, hu, hA, hMain⟩ := hxReceipt
  have hSecond : R (Real.exp u) - A * S (Real.exp u) ≤ x ^ p := by
    exact (le_abs_self _).trans (by simpa only [neg_neg] using hCorrection u A hu hA)
  have hxPos : 0 < x := zero_lt_one.trans_le hx
  calc
    R x ≤ (C + 1) * x ^ p := by linarith only [hMain, hSecond]
    _ ≤ x ^ (q - p) * x ^ p := mul_le_mul_of_nonneg_right hxAbsorb (Real.rpow_nonneg hxPos.le _)
    _ = x ^ q := by
      rw [← Real.rpow_add hxPos, sub_add_cancel]

end Zeta23.Step4Compression.Analytic.GWIN
