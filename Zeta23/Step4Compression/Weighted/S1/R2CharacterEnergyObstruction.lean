import Zeta23.Step4Compression.Weighted.S1.BadDensity
import Zeta23.Step4Compression.Common.RateLemmas
import Zeta23.Step4Compression.Weighted.S2.SelectedPrimeConsequences

/-!
# Character-zero obstruction to S1 populations

A zero of any untwisted character modulo 18480 is retained by finite-height
twist avoidance. The existing S2 signed-residue bridge is reused directly.
The localization argument below adapts GeneralWeightedGrowth's zeta proof
to that arbitrary character zero; the actual arithmetic field is unchanged.

The conductor and energy threshold remain fixed before the horizon.
No arithmetic upper, RH, GRH or matching-order supplier is assumed.
These are obstruction results, not an independent S1 supplier.
-/

noncomputable section
open Complex DirichletCharacter Filter Set
open scoped BigOperators Topology
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common

namespace Zeta23.Step4Compression.Weighted.S1.R2CharacterEnergyObstruction

/-- The complete-window localization and signed pole data apply to an
arbitrary untwisted character zero. Nonvanishing on Re = 1 supplies the strip
fact that the prior zeta-specific proof obtained from the zeta carrier. -/
private theorem eventual_general_energy_growth
    {d : Nat.Primes} (hd : AllowedPrime d)
    (χ : DirichletCharacter ℂ 18480) {b p L h : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0)
    (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hAvoid : TwistsAvoid d b |ρ.im|)
    (hp : 1 ≤ p) (hL : 1 < L) (_hh : 0 < h)
    (hm : h < p * L * (ρ.re - 1 / 2)) :
    ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ generalWeightedEnergy d p L Y := by
  have hρOne : ρ.re < 1 :=
    lt_of_not_ge (fun h => (entireL_ne_zero χ h) hz)
  have hp0 : 0 < p := by linarith
  have ha : 0 < ρ.re - 1 / 2 := by linarith
  have hratio : h / (p * (ρ.re - 1 / 2)) < L :=
    (div_lt_iff₀ (mul_pos hp0 ha)).2 (by
      rw [show L * (p * (ρ.re - 1 / 2)) =
        p * L * (ρ.re - 1 / 2) by ring]
      exact hm)
  obtain ⟨c, hcmax, hcL⟩ :=
    exists_between (max_lt_iff.mpr ⟨hL, hratio⟩)
  have hc : 1 < c := (le_max_left _ _).trans_lt hcmax
  have hc0 : 0 < c := by linarith
  have hpc : 0 < p * c := mul_pos hp0 hc0
  have hhc : h < p * c * (ρ.re - 1 / 2) := by
    have hcross := (div_lt_iff₀ (mul_pos hp0 ha)).1
      ((le_max_right (1 : ℝ) (h / (p * (ρ.re - 1 / 2)))).trans_lt hcmax)
    exact hcross.trans_eq (by ring)
  have hthreshold : 1 / 2 + h / (p * c) < ρ.re := by
    have hdiv : h / (p * c) < ρ.re - 1 / 2 :=
      (div_lt_iff₀ hpc).2 (by simpa [mul_comm] using hhc)
    linarith
  obtain ⟨θ, hθmax, hθρ⟩ :=
    exists_between (max_lt_iff.mpr ⟨hbρ, hthreshold⟩)
  have hbθ : b < θ := (le_max_left _ _).trans_lt hθmax
  have hθ : 1 / 2 < θ := hb.trans hbθ
  have hθb : θ - b < 1 := by linarith
  have hθmoment : h < p * c * (θ - 1 / 2) := by
    have hdiv : h / (p * c) < θ - 1 / 2 := by
      have hθlower := (le_max_right b (1 / 2 + h / (p * c))).trans_lt hθmax
      linarith
    have hcross := (div_lt_iff₀ hpc).1 hdiv
    exact hcross.trans_eq (by ring)
  have hwidth : 0 < L / c - 1 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ hc0).2 (by simpa using hcL)
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  have hbad : ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧
        generalPositiveWindowEnergy (weightedRamp d) p L Y ≤ Y ^ h := by
    intro B
    obtain ⟨Y, hY, hlt⟩ := hn (max B 2)
    exact ⟨Y, hY, hlt.le⟩
  have hW := shifted_windowHypU_of_cofinal_general_energy (b := b)
    (fun _ _ hu => weightedRamp_continuousOn d hu)
    hp hc hcL hθ hθmoment hbad
  obtain ⟨F, hP⟩ :=
    weighted_shifted_poleData d hd hb (abs_nonneg _) hAvoid
  have hPole : ρ - (b : ℂ) ∈ shiftedPoleSet (weightedResidue d) b := by
    change 0 < (ρ - (b : ℂ)).re ∧
      weightedResidue d ((ρ - (b : ℂ)) + (b : ℂ)) ≠ 0
    rw [sub_add_cancel, Complex.sub_re, Complex.ofReal_re]
    exact ⟨sub_pos.mpr hbρ,
      Zeta23.Step4Compression.Weighted.S2.weightedResidue_ne_zero_of_untwisted_zero
        (by linarith) χ hz hbρ.le le_rfl hAvoid⟩
  have hconf := Deduction.landau_window hP
    (sub_pos.mpr hbθ) hθb hwidth hW _ hPole
  rw [Complex.sub_re, Complex.ofReal_re] at hconf
  linarith

/-- Actual quadratic positive energy grows on every sufficiently late
complete window. The threshold may depend on the fixed auxiliary prime. -/
theorem eventual_weighted_energy_growth_of_untwisted_zero
    {d : Nat.Primes} (hd : AllowedPrime d)
    (χ : DirichletCharacter ℂ 18480) {b h : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hAvoid : TwistsAvoid d b |ρ.im|) (hh : 0 < h)
    (hm : h < 3 * (ρ.re - 1 / 2)) :
    ∀ᶠ Y : ℝ in atTop, Y ^ h ≤ weightedEnergy d Y := by
  have hm' : h < (2 : ℝ) * (3 / 2) * (ρ.re - 1 / 2) := by
    nlinarith [hm]
  have hG := eventual_general_energy_growth (p := 2) (L := 3 / 2)
    hd χ hz hb hbρ hAvoid (by norm_num) (by norm_num) hh hm'
  filter_upwards [hG, eventually_ge_atTop (2 : ℝ)] with Y hGY hY2
  rw [← generalWeightedEnergy_two_three_halves d Y hY2]
  exact hGY

/-- A fixed amplitude cannot overcome the strict exponent gap. The cofinal
Good windows are used after the fixed-prime lower threshold is chosen. -/
theorem not_good_of_untwisted_zero
    {d : Nat.Primes} (hd : AllowedPrime d)
    (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hAvoid : TwistsAvoid d b |ρ.im|) (hκ : 0 ≤ κ)
    (hgap : κ < 3 * (ρ.re - 1 / 2)) :
    ¬ Good κ d := by
  rintro ⟨_, C, _, hu⟩
  obtain ⟨h, hκh, hm⟩ := exists_between hgap
  have hh : 0 < h := hκ.trans_lt hκh
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (eventual_weighted_energy_growth_of_untwisted_zero
      hd χ hz hb hbρ hAvoid hh hm)
  obtain ⟨B', hB'⟩ := eventual_strict_power_gap h κ C hκh
  obtain ⟨Y, hY, hYU⟩ := hu (max B B')
  have hlate : max B B' ≤ Y := (le_max_left _ _).trans hY
  exact (not_lt_of_ge
    ((hB Y ((le_max_left _ _).trans hlate)).trans hYU))
    (hB' Y ((le_max_right _ _).trans hlate))

/-- Below the character-zero energy exponent, every Good prime is forced
into the genuine finite-height twist exceptional set. -/
theorem good_subset_bad_of_untwisted_zero
    (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hκ : 0 ≤ κ) (hgap : κ < 3 * (ρ.re - 1 / 2)) :
    {d : Nat.Primes | Good κ d} ⊆ Bad b |ρ.im| := by
  intro d hg
  change AllowedPrime d ∧ ¬ TwistsAvoid d b |ρ.im|
  refine ⟨hg.1, ?_⟩
  intro hAvoid
  exact (not_good_of_untwisted_zero hg.1 χ hz hb hbρ hAvoid hκ hgap) hg

/-- This is a counting upper bound, not only failure of an individual
selected prime or of a full-range supplier. -/
theorem powerSaving_good_of_untwisted_zero
    (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hκ : 0 ≤ κ) (hgap : κ < 3 * (ρ.re - 1 / 2)) :
    PowerSavingCount {d : Nat.Primes | Good κ d} := by
  have hsub := good_subset_bad_of_untwisted_zero χ hz hb hbρ hκ hgap
  obtain ⟨η, hη, hη1, C, hC, X₀, upper⟩ :=
    bad_count_power_saving b |ρ.im| hb (abs_nonneg _)
  refine ⟨η, hη, hη1, C, hC, X₀, fun X hX => ?_⟩
  exact (Nat.cast_le.mpr (primeCountBelow_mono hsub X)).trans (upper X hX)

end Zeta23.Step4Compression.Weighted.S1.R2CharacterEnergyObstruction
