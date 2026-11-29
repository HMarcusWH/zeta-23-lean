import Zeta23.OPICATerminal.Analytic.Weighted.GeneralWeightedGrowth
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

/-! Quantitative confinement on a finite height strip, and one fixed auxiliary
prime for a finite population of actual zeros. -/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace Zeta23.OPICATerminal.Weighted

/-- The amplitude is fixed before requesting a late window. Different primes
and exponents may have different amplitudes and different windows. -/
def CofinalGeneralWeightedUpper (d : Nat.Primes) (p L κ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ B : ℝ, ∃ Y : ℝ,
    max B 2 ≤ Y ∧ generalWeightedEnergy d p L Y ≤ C * Y ^ κ

private theorem exponent_le_of_eventual_lower_and_cofinal_upper {E : ℝ → ℝ}
    {h κ C : ℝ} (hlower : ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ E Y)
    (hupper : ∀ B : ℝ, ∃ Y : ℝ, max B 2 ≤ Y ∧ E Y ≤ C * Y ^ κ) : h ≤ κ := by
  by_contra! hκh
  obtain ⟨X, hX⟩ := eventually_atTop.mp hlower
  obtain ⟨X', hX'⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hκh)).eventually_ge_atTop (C + 1))
  obtain ⟨Y, hY, henergy⟩ := hupper (max X X')
  have hlate := (le_max_left (max X X') (2 : ℝ)).trans hY
  have hYpos : 0 < Y := (by norm_num : (0 : ℝ) < 2).trans_le
    ((le_max_right (max X X') (2 : ℝ)).trans hY)
  have hcoefficient : C < Y ^ (h - κ) := by
    have hY' := hX' Y ((le_max_right X X').trans hlate)
    linarith
  have hstrict : E Y < Y ^ h := calc
    E Y ≤ C * Y ^ κ := henergy
    _ < Y ^ (h - κ) * Y ^ κ :=
      mul_lt_mul_of_pos_right hcoefficient (Real.rpow_pos_of_pos hYpos _)
    _ = Y ^ h := by rw [← Real.rpow_add hYpos, sub_add_cancel]
  exact (not_le_of_gt hstrict) (hX Y ((le_max_left X X').trans hlate))

theorem twistsAvoid_of_height_le {d : Nat.Primes} {b T U : ℝ}
    (hAvoid : TwistsAvoid d b T) (hUT : U ≤ T) : TwistsAvoid d b U :=
  fun χ s hs hi => hAvoid χ s hs (hi.trans hUT)

/-- A finite height band is invariant under zeta reflection. Consequently a
right-hand bound in this band is equivalent to the symmetric strip bound. -/
theorem regional_abs_re_sub_half_le_iff_right {T r : ℝ} :
    (∀ ρ ∈ zetaZeroConfig.carrier, |ρ.im| ≤ T → |ρ.re - 1 / 2| ≤ r) ↔
      ∀ ρ ∈ zetaZeroConfig.carrier, |ρ.im| ≤ T → ρ.re ≤ 1 / 2 + r := by
  constructor
  · intro h ρ hρ hi
    have hr := (abs_le.mp (h ρ hρ hi)).2
    linarith
  · intro h ρ hρ hi
    have hr := h ρ hρ hi
    have hre : (reflect ρ).re = 1 - ρ.re := by simp [reflect]
    have him : (reflect ρ).im = ρ.im := by simp [reflect]
    have hr' := h (reflect ρ) (zetaZeroConfig.reflect_mem ρ hρ) (by simpa [him] using hi)
    rw [hre] at hr'
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One admissible prime suffices for a finite-height exclusion result if it
already has simultaneous twist avoidance on that same height band. -/
theorem regional_abs_re_sub_half_le_of_cofinal_general_weighted_upper
    {d : Nat.Primes} {b T p L κ : ℝ} (hd : AllowedPrime d) (hb : 1 / 2 < b)
    (_hT : 0 ≤ T) (hAvoid : TwistsAvoid d b T) (hp : 1 ≤ p) (hL : 1 < L)
    (hκ : 0 ≤ κ) (hu : CofinalGeneralWeightedUpper d p L κ) :
    ∀ ρ ∈ zetaZeroConfig.carrier, |ρ.im| ≤ T →
      |ρ.re - 1 / 2| ≤ max (b - 1 / 2) (κ / (p * L)) := by
  apply regional_abs_re_sub_half_le_iff_right.mpr
  intro ρ hρ hi
  by_contra! hbad
  have hdisp : max (b - 1 / 2) (κ / (p * L)) < ρ.re - 1 / 2 := by linarith
  have hbρ : b < ρ.re := by linarith [(le_max_left (b - 1 / 2) (κ / (p * L))).trans_lt hdisp]
  have hpl : 0 < p * L := mul_pos (by linarith) (by linarith)
  have hgap : κ < p * L * (ρ.re - 1 / 2) := by
    have h := (div_lt_iff₀ hpl).mp
      ((le_max_right (b - 1 / 2) (κ / (p * L))).trans_lt hdisp)
    simpa [mul_comm] using h
  obtain ⟨h, hκh, hhρ⟩ := exists_between hgap
  have hlower := eventual_general_weighted_energy_growth_of_right_zero hd hb hbρ hρ
    (twistsAvoid_of_height_le hAvoid hi) hp hL (hκ.trans_lt hκh) hhρ
  obtain ⟨C, hupper⟩ := hu
  exact (not_le_of_gt hκh) (exponent_le_of_eventual_lower_and_cofinal_upper hlower hupper)

/-- Simultaneous avoidance keeps the signed residues of every zero in a finite
nonempty right-half population visible under one common twist. -/
theorem exists_one_allowed_prime_visible_on_finite_zero_population
    (zeros : Finset ℂ) (hne : zeros.Nonempty)
    (hzeros : ∀ ρ ∈ zeros, ρ ∈ zetaZeroConfig.carrier ∧ 1 / 2 < ρ.re) :
    ∃ (d : Nat.Primes) (b T : ℝ), AllowedPrime d ∧ 1 / 2 < b ∧ 0 ≤ T ∧
      TwistsAvoid d b T ∧
      ∀ ρ ∈ zeros, b < ρ.re ∧ |ρ.im| ≤ T ∧ weightedResidue d ρ ≠ 0 := by
  classical
  obtain ⟨ρ₀, hρ₀, hmin⟩ := Finset.exists_min_image zeros (fun ρ : ℂ => ρ.re) hne
  obtain ⟨b, hb, hbρ₀⟩ := exists_between (hzeros ρ₀ hρ₀).2
  let T := zeros.sup' hne fun ρ => |ρ.im|
  have hheight (ρ : ℂ) (hρ : ρ ∈ zeros) : |ρ.im| ≤ T := Finset.le_sup' (fun z : ℂ => |z.im|) hρ
  obtain ⟨d, hd, hAvoid⟩ := exists_allowed_twistsAvoid (T := T) hb
  refine ⟨d, b, T, hd, hb, (abs_nonneg ρ₀.im).trans (hheight ρ₀ hρ₀), hAvoid, ?_⟩
  intro ρ hρ
  have hbρ := hbρ₀.trans_le (hmin ρ hρ)
  exact ⟨hbρ, hheight ρ hρ,
    weightedResidue_ne_zero_at_actual_zero (hzeros ρ hρ).1 hbρ.le (hheight ρ hρ) hAvoid⟩

/-- The common auxiliary prime is chosen before selecting a zero in the given
population or any of the moment, window, and growth parameters. -/
theorem exists_one_allowed_prime_growth_on_finite_zero_population
    (zeros : Finset ℂ) (hne : zeros.Nonempty)
    (hzeros : ∀ ρ ∈ zeros, ρ ∈ zetaZeroConfig.carrier ∧ 1 / 2 < ρ.re) :
    ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ ρ ∈ zeros, ∀ {p L h : ℝ}, 1 ≤ p → 1 < L → 0 < h →
        h < p * L * (ρ.re - 1 / 2) →
        ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ generalWeightedEnergy d p L Y := by
  obtain ⟨d, b, T, hd, hb, _, hAvoid, hgeometry⟩ :=
    exists_one_allowed_prime_visible_on_finite_zero_population zeros hne hzeros
  refine ⟨d, hd, ?_⟩
  intro ρ hρ p L h hp hL hh hgap
  obtain ⟨hbρ, hi, _⟩ := hgeometry ρ hρ
  exact eventual_general_weighted_energy_growth_of_right_zero hd hb hbρ (hzeros ρ hρ).1
    (twistsAvoid_of_height_le hAvoid hi) hp hL hh hgap

/-- The cofinal upper-window family bounds the true maximal displacement. -/
theorem displacement_le_of_all_cofinal_general_weighted_upper {p L κ : ℝ}
    (hp : 1 ≤ p) (hL : 1 < L) (hκ : 0 ≤ κ)
    (hu : ∀ d : Nat.Primes, AllowedPrime d → CofinalGeneralWeightedUpper d p L κ) :
    displacement ≤ κ / (p * L) := by
  by_contra! hbad
  have hpl : 0 < p * L := mul_pos (by linarith) (by linarith)
  have hgap : κ < p * L * displacement := by
    simpa [mul_comm] using (div_lt_iff₀ hpl).mp hbad
  obtain ⟨h, hκh, hhd⟩ := exists_between hgap
  obtain ⟨d, hd, hlower⟩ := exists_general_weighted_energy_growth hp hL (hκ.trans_lt hκh) hhd
  obtain ⟨C, hupper⟩ := hu d hd
  exact (not_le_of_gt hκh) (exponent_le_of_eventual_lower_and_cofinal_upper hlower hupper)

/-- A sequence of nonnegative exponents tending to zero suffices. The proof
chooses one exponent and one horizon after establishing the hypothetical gap. -/
theorem displacement_eq_zero_of_general_weighted_upper_sequence {p L : ℝ} {κ : ℕ → ℝ}
    (hp : 1 ≤ p) (hL : 1 < L) (hκ : ∀ n, 0 ≤ κ n) (hlim : Tendsto κ atTop (𝓝 0))
    (hu : ∀ n d, AllowedPrime d → CofinalGeneralWeightedUpper d p L (κ n)) :
    displacement = 0 := by
  apply le_antisymm ?_ displacement_nonneg
  by_contra! hdisp
  have hpl : 0 < p * L := mul_pos (by linarith) (by linarith)
  have hevent : ∀ᶠ n in atTop, κ n < p * L * displacement :=
    hlim.eventually (Iio_mem_nhds (mul_pos hpl hdisp))
  obtain ⟨n, hn⟩ := hevent.exists
  have hbound := displacement_le_of_all_cofinal_general_weighted_upper hp hL (hκ n) (hu n)
  rw [le_div_iff₀ hpl] at hbound
  exact (not_le_of_gt hn) (by simpa [mul_comm] using hbound)

end Zeta23.OPICATerminal.Weighted
