import Zeta23.OPICATerminal.Analytic.GeneralPositiveEnergyWindow
import Zeta23.OPICATerminal.Analytic.Weighted.WeightedPoleData
import Zeta23.OPICATerminal.Analytic.LandauTheorems.landauWindow
import Zeta23.OPICATerminal.DisplacementCore

/-! Fixed auxiliary primes give generalized positive-energy growth from actual zeros. -/

noncomputable section

open Filter Set

namespace Zeta23.OPICATerminal.Weighted

/-- The positive moment of the exact quadratic-twist weighted ramp. -/
def generalWeightedEnergy (d : Nat.Primes) (p L Y : ℝ) : ℝ :=
  generalPositiveWindowEnergy (weightedRamp d) p L Y

theorem generalWeightedEnergy_two_three_halves (d : Nat.Primes) (Y : ℝ) (hY : 2 ≤ Y) :
    generalWeightedEnergy d 2 (3/2) Y = weightedEnergy d Y :=
  generalPositiveWindowEnergy_quadratic (weightedRamp d) (by linarith)

/-- Retaining one pole by twist avoidance yields eventual growth at every
strictly smaller admissible exponent of the generalized energy. -/
theorem eventual_general_weighted_energy_growth_of_right_zero
    {d : Nat.Primes} (hd : AllowedPrime d) {b p L h : ℝ} {ρ : ℂ}
    (hb : 1/2 < b) (hbρ : b < ρ.re) (hρ : ρ ∈ zetaZeroConfig.carrier)
    (hAvoid : TwistsAvoid d b |ρ.im|) (hp : 1 ≤ p) (hL : 1 < L)
    (_hh : 0 < h) (hm : h < p*L*(ρ.re - 1/2)) :
    ∀ᶠ Y : ℝ in atTop, Y^h ≤ generalWeightedEnergy d p L Y := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < ρ.re - 1/2 := by linarith
  have hratio : h/(p*(ρ.re-1/2)) < L := (div_lt_iff₀ (mul_pos hp0 ha)).2 (by
    rw [show L * (p * (ρ.re-1/2)) = p*L*(ρ.re-1/2) by ring]
    exact hm)
  obtain ⟨c, hcmax, hcL⟩ := exists_between (max_lt_iff.mpr ⟨hL, hratio⟩)
  have hc : 1 < c := (le_max_left _ _).trans_lt hcmax
  have hc0 : 0 < c := by linarith
  have hpc : 0 < p*c := mul_pos hp0 hc0
  have hhc : h < p*c*(ρ.re-1/2) := by
    have hcross := (div_lt_iff₀ (mul_pos hp0 ha)).1
      ((le_max_right (1 : ℝ) (h/(p*(ρ.re-1/2)))).trans_lt hcmax)
    exact hcross.trans_eq (by ring)
  have hthreshold : 1/2 + h/(p*c) < ρ.re := by
    have hdiv : h/(p*c) < ρ.re-1/2 :=
      (div_lt_iff₀ hpc).2 (by simpa [mul_comm] using hhc)
    linarith
  obtain ⟨θ, hθmax, hθρ⟩ := exists_between (max_lt_iff.mpr ⟨hbρ, hthreshold⟩)
  have hbθ : b < θ := (le_max_left _ _).trans_lt hθmax
  have hθ : 1/2 < θ := hb.trans hbθ
  have hθb : θ-b < 1 := by
    have hstrip := (zetaZeroConfig.strip ρ hρ).2
    linarith
  have hθmoment : h < p*c*(θ-1/2) := by
    have hdiv : h/(p*c) < θ-1/2 := by
      have hθlower := (le_max_right b (1/2 + h/(p*c))).trans_lt hθmax
      linarith
    have hcross := (div_lt_iff₀ hpc).1 hdiv
    exact hcross.trans_eq (by ring)
  have hwidth : 0 < L/c-1 := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ hc0).2 (by simpa using hcL)
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  have hbad : ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ generalPositiveWindowEnergy (weightedRamp d) p L Y ≤ Y^h := by
    intro B
    obtain ⟨Y, hY, hlt⟩ := hn (max B 2)
    exact ⟨Y, hY, hlt.le⟩
  have hW := shifted_windowHypU_of_cofinal_general_energy (b := b)
    (fun _ _ hu => weightedRamp_continuousOn d hu)
    hp hc hcL hθ hθmoment hbad
  obtain ⟨F, hP⟩ := weighted_shifted_poleData d hd hb (abs_nonneg _) hAvoid
  have hPole : ρ - (b : ℂ) ∈ shiftedPoleSet (weightedResidue d) b := by
    change 0 < (ρ - (b : ℂ)).re ∧ weightedResidue d ((ρ - (b : ℂ)) + (b : ℂ)) ≠ 0
    rw [sub_add_cancel, Complex.sub_re, Complex.ofReal_re]
    exact ⟨sub_pos.mpr hbρ, weightedResidue_ne_zero_at_actual_zero hρ hbρ.le le_rfl hAvoid⟩
  have hconf := Deduction.landau_window hP (sub_pos.mpr hbθ) hθb hwidth hW _ hPole
  rw [Complex.sub_re, Complex.ofReal_re] at hconf
  linarith

/-- The actual zero determines a single auxiliary prime before the moment,
window exponent and growth rate are chosen. -/
theorem exists_fixed_twist_general_weighted_energy_growth_of_right_zero
    {ρ : ℂ} (hρ : ρ ∈ zetaZeroConfig.carrier) (hρre : 1/2 < ρ.re) :
    ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ {p L h : ℝ}, 1 ≤ p → 1 < L → 0 < h → h < p*L*(ρ.re-1/2) →
        ∀ᶠ Y : ℝ in atTop, Y^h ≤ generalWeightedEnergy d p L Y := by
  obtain ⟨b, hb, hbρ⟩ := exists_between hρre
  obtain ⟨d, hd, hAvoid⟩ := exists_allowed_twistsAvoid (T := |ρ.im|) hb
  exact ⟨d, hd, fun hp hL hh hm =>
    eventual_general_weighted_energy_growth_of_right_zero hd hb hbρ hρ hAvoid hp hL hh hm⟩

/-- A strict fraction of the displacement is realized by an actual right-half
zero. The supremum need not be attained. -/
theorem exists_general_weighted_energy_growth {p L h : ℝ}
    (hp : 1 ≤ p) (hL : 1 < L) (hh : 0 < h) (hha : h < p*L*displacement) :
    ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ᶠ Y : ℝ in atTop, Y^h ≤ generalWeightedEnergy d p L Y := by
  have hpl : 0 < p*L := mul_pos (by linarith) (by linarith)
  let θ : ℝ := 1/2 + h/(p*L)
  have hθ : 1/2 < θ := by
    dsimp [θ]
    linarith [div_pos hh hpl]
  have hθa : θ-1/2 < displacement := by
    have hdiv : h/(p*L) < displacement :=
      (div_lt_iff₀ hpl).2 (by simpa [mul_comm] using hha)
    dsimp [θ]
    linarith
  obtain ⟨ρ, hρ, hθρ⟩ := exists_right_zero_of_lt_displacement hθ.le hθa
  obtain ⟨d, hd, hgrowth⟩ :=
    exists_fixed_twist_general_weighted_energy_growth_of_right_zero hρ (hθ.trans hθρ)
  refine ⟨d, hd, hgrowth hp hL hh ?_⟩
  have hdlt : h/(p*L) < ρ.re-1/2 := by
    dsimp [θ] at hθρ
    linarith
  exact (div_lt_iff₀ hpl).1 hdlt |>.trans_eq (by ring)

end Zeta23.OPICATerminal.Weighted
