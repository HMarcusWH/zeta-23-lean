import Zeta23.RHReference.NativeDirect.GeneralizedRateTransfer
import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
import Zeta23.OPICATerminal.Analytic.LiteralRampBound.DisplacementBound

/-!
# Literal prime-ramp rate transfer

The exact literal envelope and weighted growth share the actual-zero
displacement. The transfer preserves the weighted twist selected before
the horizon. The literal source itself remains unweighted.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology
open Zeta23.OPICATerminal
open Zeta23.OPICATerminal.Weighted
open Zeta23.OPICATerminal.LiteralRampBound
open Zeta23.OPICARound6.PrimeDeficit

namespace Zeta23.RHReference.NativeDirect

/-- The literal envelope fixes its amplitude before the observation
parameters, the admissible prime, the horizon and all evaluation points. -/
theorem exists_uniform_literal_rate_transfer_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p L ε : ℝ}, 1 ≤ p → 1 < L → 0 < ε →
      ∃ d : Nat.Primes, AllowedPrime d ∧
        ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
          |literalG (Y ^ u)| ≤
            K * Y ^ (u * (1 / 2 + ε)) * (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L)) := by
  obtain ⟨K, hK, hbound⟩ := literal_ramp_abs_le_displacement
  have hindex : ∃ d : Nat.Primes, AllowedPrime d := by
    obtain ⟨d, hd, _⟩ := exists_allowed_twistsAvoid (b := 3 / 4) (T := 0) (by norm_num)
    exact ⟨d, hd⟩
  refine ⟨K, hK, ?_⟩
  intro p L ε hp hL hε
  have hr : 0 < p * L := mul_pos (by linarith) (by linarith)
  exact exists_eventually_abs_rate_transfer
    (E := fun d Y => generalWeightedEnergy d p L Y)
    hr hε hK hindex
    (fun _ _ _ hY => general_positive_window_energy_nonneg hY hL.le)
    hbound (fun {h} hh hha => exists_general_weighted_energy_growth (h := h) hp hL hh hha)

/-- The exact literal ramp is controlled throughout every power window by one
weighted energy observation at its left endpoint. -/
theorem exists_eventually_literal_abs_rate_transfer
    {p L ε : ℝ} (hp : 1 ≤ p) (hL : 1 < L) (hε : 0 < ε) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
        |literalG (Y ^ u)| ≤
          K * Y ^ (u * (1 / 2 + ε)) * (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L)) := by
  obtain ⟨K, hK, h⟩ := exists_uniform_literal_rate_transfer_constant
  obtain ⟨d, hd, htransfer⟩ := h hp hL hε
  exact ⟨d, hd, K, hK, htransfer⟩

private theorem literal_normalized_rate_transfer_of_abs
    {Y e r ε K u : ℝ} (hY : 2 ≤ Y)
    (h : |literalG (Y ^ u)| ≤ K * Y ^ (u * (1 / 2 + ε)) * (1 + e) ^ (u / r)) :
    |literalG (Y ^ u)| / Y ^ (u / 2) ≤ K * Y ^ (u * ε) * (1 + e) ^ (u / r) := by
  have hYpos : 0 < Y := by linarith
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hYpos _)).2
  calc
    |literalG (Y ^ u)| ≤ K * Y ^ (u * (1 / 2 + ε)) * (1 + e) ^ (u / r) := h
    _ = (K * Y ^ (u * ε) * (1 + e) ^ (u / r)) * Y ^ (u / 2) := by
      rw [show u * (1 / 2 + ε) = u * ε + u / 2 by ring, Real.rpow_add hYpos]
      ring

/-- XXXV.6 in normalized form. On the same tail the estimate holds, in
particular, simultaneously for all (1 ≤ u ≤ L). -/
theorem exists_eventually_literal_rate_transfer
    {p L ε : ℝ} (hp : 1 ≤ p) (hL : 1 < L) (hε : 0 < ε) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
        |literalG (Y ^ u)| / Y ^ (u / 2) ≤
          K * Y ^ (u * ε) * (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L)) := by
  obtain ⟨d, hd, K, hK, htransfer⟩ := exists_eventually_literal_abs_rate_transfer hp hL hε
  refine ⟨d, hd, K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), htransfer] with Y hY h
  intro u hu
  exact literal_normalized_rate_transfer_of_abs hY (h u hu)

/-- Fix the auxiliary prime before the moment and window parameters by
preserving one actual right-half zero. The onset can depend on the parameters. -/
theorem exists_fixed_twist_eventually_literal_rate_transfer
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ {p L : ℝ}, 1 ≤ p → 1 < L →
        ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
          |literalG (Y ^ u)| / Y ^ (u / 2) ≤
            K * Y ^ (u * ε) * (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L)) := by
  obtain ⟨K, hK, hbound⟩ := literal_ramp_abs_le_displacement
  have hselect : ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ {p L : ℝ}, 1 ≤ p → 1 < L →
        ∀ᶠ Y : ℝ in atTop, displacement ≤ ε ∨
          Y ^ (p * L * (displacement - ε)) ≤ generalWeightedEnergy d p L Y := by
    by_cases hsmall : displacement ≤ ε
    · obtain ⟨d, hd, _⟩ := exists_allowed_twistsAvoid (b := 3 / 4) (T := 0) (by norm_num)
      exact ⟨d, hd, fun _ _ => Eventually.of_forall (fun _ => Or.inl hsmall)⟩
    · let s : ℝ := 1 / 2 + (displacement - ε)
      have hs : 1 / 2 < s := by dsimp [s]; linarith
      have hsa : s - 1 / 2 < displacement := by dsimp [s]; linarith
      obtain ⟨ρ, hρ, hsρ⟩ := exists_right_zero_of_lt_displacement hs.le hsa
      obtain ⟨d, hd, hgrowth⟩ :=
        exists_fixed_twist_general_weighted_energy_growth_of_right_zero hρ (hs.trans hsρ)
      refine ⟨d, hd, ?_⟩
      intro p L hp hL
      have hr : 0 < p * L := mul_pos (by linarith) (by linarith)
      have hpos : 0 < p * L * (displacement - ε) := mul_pos hr (by linarith)
      have hgap : displacement - ε < ρ.re - 1 / 2 := by dsimp [s] at hsρ; linarith
      exact (hgrowth hp hL hpos (mul_lt_mul_of_pos_left hgap hr)).mono (fun _ hy => Or.inr hy)
  obtain ⟨d, hd, hcase⟩ := hselect
  refine ⟨d, hd, K, hK, ?_⟩
  intro p L hp hL
  have hr : 0 < p * L := mul_pos (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hcase hp hL] with Y hY h
  intro u hu
  have he : 0 ≤ generalWeightedEnergy d p L Y := general_positive_window_energy_nonneg hY hL.le
  have hscalar := displacement_power_le_of_growth_at hY he hr h
  exact literal_normalized_rate_transfer_of_abs hY
    (abs_rate_transfer_of_displacement_power hY he hK hbound hscalar u hu)

/-- XXXV.5 in the generalized power form, evaluated at the left endpoint. -/
theorem exists_eventually_literal_power_le_weighted_energy
    {p L ε : ℝ} (hp : 1 ≤ p) (hL : 1 < L) (hε : 0 < ε) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ Y : ℝ in atTop, |literalG Y| ^ (p * L) ≤
        K ^ (p * L) * Y ^ ((p * L) * (1 / 2 + ε)) * (1 + generalWeightedEnergy d p L Y) := by
  obtain ⟨d, hd, K, hK, htransfer⟩ := exists_eventually_literal_abs_rate_transfer hp hL hε
  have hr : 0 < p * L := mul_pos (by linarith) (by linarith)
  refine ⟨d, hd, K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), htransfer] with Y hY h
  have hleft := h 1 le_rfl
  simp only [Real.rpow_one, one_mul] at hleft
  exact abs_power_le_of_abs_rate_transfer hY
    (general_positive_window_energy_nonneg hY hL.le) hr hK hleft

/-- The generalized construction recovers the previous cubic statement
with the exact legacy quadratic energy. -/
theorem literal_ramp_cube_le_weighted_energy_via_general_rate_transfer
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ Y : ℝ in atTop,
        |literalG Y| ^ 3 ≤ K ^ 3 * Y ^ (3 / 2 + 3 * ε) * (1 + weightedEnergy d Y) := by
  obtain ⟨d, hd, K, hK, htransfer⟩ :=
    exists_eventually_literal_power_le_weighted_energy
      (p := 2) (L := 3 / 2) (by norm_num) (by norm_num) hε
  refine ⟨d, hd, K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), htransfer] with Y hY h
  have hexponent : (↑(3 : ℕ) : ℝ) * (1 / 2 + ε) = 3 / 2 + 3 * ε := by
    push_cast
    ring
  rw [generalWeightedEnergy_two_three_halves d Y hY,
    show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, hexponent] at h
  exact h

/-- XXXV.7 with a weighted upper estimate at the same horizon. No
eventual upper bound is needed for this pointwise window conclusion. -/
theorem literal_abs_upper_on_weighted_power_window_of_rate_transfer
    {d : Nat.Primes} {p L ε Y K C κ : ℝ}
    (hp : 1 ≤ p) (hL : 1 < L) (hY : 2 ≤ Y)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (htransfer : ∀ u : ℝ, 1 ≤ u →
      |literalG (Y ^ u)| ≤
        K * Y ^ (u * (1 / 2 + ε)) * (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L)))
    (hupper : generalWeightedEnergy d p L Y ≤ C * Y ^ κ) :
    ∀ x ∈ Set.Icc Y (Y ^ L), |literalG x| ≤ K * (1 + C) ^ (1 / p) * x ^ (1 / 2 + ε + κ / (p * L)) := by
  have hr : 0 < p * L := mul_pos (by linarith) (by linarith)
  have hamp : L / (p * L) = 1 / p := by
    field_simp [show p ≠ 0 by linarith, show L ≠ 0 by linarith]
  simpa only [hamp] using abs_upper_on_power_window_of_rate_transfer hY hr hL.le hK
    (general_positive_window_energy_nonneg hY hL.le) hC hκ htransfer hupper

/-- Cofinal weighted horizons supply complete literal windows. The literal
evaluation scale (U) may be the native (3/2) independently of (L). -/
theorem cofinal_literal_abs_upper_windows_of_weighted_rate_transfer
    {d : Nat.Primes} {p L ε K C κ U t : ℝ}
    (hp : 1 ≤ p) (hL : 1 < L) (hU : 1 ≤ U)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (ht : ε + κ / (p * L) < t)
    (htransfer : ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
      |literalG (Y ^ u)| ≤
        K * Y ^ (u * (1 / 2 + ε)) * (1 + generalWeightedEnergy d p L Y) ^ (u / (p * L)))
    (hupper : ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ generalWeightedEnergy d p L Y ≤ C * Y ^ κ) :
    ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ ∀ x ∈ Set.Icc Y (Y ^ U), |literalG x| ≤ x ^ (1 / 2 + t) := by
  have hr : 0 < p * L := mul_pos (by linarith) (by linarith)
  exact cofinal_abs_upper_windows_of_rate_transfer hr hU hK hC hκ ht
    (fun _ hY => general_positive_window_energy_nonneg hY hL.le) htransfer hupper

end Zeta23.RHReference.NativeDirect
