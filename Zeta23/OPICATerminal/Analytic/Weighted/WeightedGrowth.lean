import Zeta23.OPICATerminal.Analytic.Weighted.WeightedPoleData
import Zeta23.OPICATerminal.Analytic.LandauTheorems.landauWindow
import Zeta23.OPICATerminal.DisplacementCore

/-! A right zero forces large weighted energy on every sufficiently late window. -/
noncomputable section
open Filter Set
open Zeta23.ExceptionalZero

namespace Zeta23.OPICATerminal.Weighted

theorem eventual_weighted_energy_growth_of_right_zero
    {d : Nat.Primes} (hd : AllowedPrime d) {b θ c h : ℝ} {ρ : ℂ}
    (hb : 1/2 < b) (hbθ : b < θ) (hθ : θ < 1)
    (hc : 1 < c) (hc' : c < 3/2) (hh : 0 < h)
    (hm : h < c*(2*θ-1))
    (hρ : ρ ∈ zetaZeroConfig.carrier) (hr : θ < ρ.re)
    (hAvoid : TwistsAvoid d b |ρ.im|) :
    ∀ᶠ Y : ℝ in atTop, Y^h ≤ weightedEnergy d Y := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  have hbad : ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ positiveWindowEnergy (weightedRamp d) Y ≤ Y^h := by
    intro B
    obtain ⟨Y, hY, hlt⟩ := hn (max B 2)
    exact ⟨Y, hY, hlt.le⟩
  have hb₀ : 0 ≤ b := by linarith
  have hθ₀ : 1/2 < θ := hb.trans hbθ
  have hθb : θ-b < 1 := by linarith
  have hwidth : 0 < (3/2)/c-1 := by
    apply sub_pos.mpr
    exact (lt_div_iff0 (by linarith : 0 < c)).2 (by linarith)
  have hW := shifted_windowHypU_of_cofinal_energy
    (fun _ _ hu => weightedRamp_continuousOn d hu)
    hb₀ hbθ hθb hc hc' hθ₀ hh hm hbad
  obtain ⟨F, hP⟩ := weighted_shifted_poleData d hd hb (abs_nonneg _) hAvoid
  have hpole : ρ - (b : ℂ) ∈ shiftedPoleSet (weightedResidue d) b := by
    change 0 < (ρ - (b : ℂ)).re ∧ weightedResidue d ((ρ - (b : ℂ)) + (b : ℂ)) ≠ 0
    rw [sub_add_cancel, Complex.sub_re, Complex.ofReal_re]
    exact ⟨sub_pos.mpr (hbθ.trans hr),
      weightedResidue_ne_zero_at_actual_zero hρ (hbθ.trans hr).le le_rfl hAvoid⟩
  have hconf := Deduction.landau_window hP (sub_pos.mpr hbθ) hθb hwidth hW _ hpole
  rw [Complex.sub_re, Complex.ofReal_re] at hconf
  linarith

/-- The auxiliary prime is fixed before the energy-window horizon is chosen. -/
theorem exists_weighted_energy_growth {h : ℝ}
    (hh : 0 < h) (hha : h < 3*displacement) :
    ∃ d : Nat.Primes, AllowedPrime d ∧
      ∀ᶠ Y : ℝ in atTop, Y^h ≤ weightedEnergy d Y := by
  let a := displacement
  have ha : 0 < a := by dsimp [a]; linarith
  have hhalf : a ≤ 1/2 := displacement_le_half
  have hratio : h/(2*a) < 3/2 :=
    (div_lt_iff0 (by positivity : 0 < 2*a)).2 (by dsimp [a]; linarith)
  have hmax : max (1:ℝ) (h/(2*a)) < 3/2 :=
    max_lt_iff.mpr ⟨by norm_num, hratio⟩
  obtain ⟨c, hc, hc'⟩ := exists_between hmax
  have hc1 : 1 < c := (le_max_left _ _).trans_lt hc
  have hcpos : 0 < c := by linarith
  have hhc : h < 2*a*c := by
    have ht := (div_lt_iff0 (by positivity : 0 < 2*a)).1 ((le_max_right _ _).trans_lt hc)
    linarith
  have ht : h/(2*c) < a :=
    (div_lt_iff0 (by positivity : 0 < 2*c)).2 (by nlinarith [hhc])
  obtain ⟨t, ht1, ht2⟩ := exists_between ht
  have ht0 : 0 < t := (div_pos hh (by positivity : 0 < 2*c)).trans ht1
  let θ := 1/2+t
  have hθ : 1/2 < θ := by dsimp [θ]; linarith
  have hθ' : θ < 1 := by dsimp [θ]; linarith
  have hm : h < c*(2*θ-1) := by
    have := (div_lt_iff0 (by positivity : 0 < 2*c)).1 ht1
    dsimp [θ]
    nlinarith
  obtain ⟨ρ, hρ, hr⟩ := exists_right_zero_of_lt_displacement hθ.le
    (show θ-1/2 < displacement by
      change θ-1/2 < a
      dsimp [θ]
      linarith)
  obtain ⟨b, hb, hbθ⟩ := exists_between hθ
  obtain ⟨d, hd, hAvoid⟩ := exists_allowed_twistsAvoid (T := |ρ.im|) hb
  exact ⟨d, hd, eventual_weighted_energy_growth_of_right_zero hd
    hb hbθ hθ' hc1 hc' hh hm hρ hr hAvoid⟩

end Zeta23.OPICATerminal.Weighted

