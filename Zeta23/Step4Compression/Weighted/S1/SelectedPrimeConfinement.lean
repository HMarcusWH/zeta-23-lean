import Zeta23.Step4Compression.Weighted.S1.BadDensity
import Zeta23.Step4Compression.Common.RateLemmas
import Zeta23.Step4Compression.Common.Displacement

noncomputable section
open Zeta23.OPICATerminal Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common Filter Set
open scoped Topology
namespace Zeta23.Step4Compression.Weighted.S1

theorem general_weighted_displacement_le_of_countRich_good (p L κ : ℝ)
    (hp : 1≤p) (hL : 1<L) (hκ : 0≤κ)
    (hG : CountRich {d | GeneralGood p L κ d}) :
    displacement ≤ κ/(p*L) := by
  by_contra hn
  have hpl : 0<p*L := mul_pos (by linarith) (by linarith)
  have hgap : κ<p*L*displacement := by
    have hh := (div_lt_iff₀ hpl).mp (lt_of_not_ge hn)
    nlinarith only [hh]
  obtain ⟨h,hκh,hha⟩ := exists_between hgap
  have hh : 0<h := hκ.trans_lt hκh
  let θ : ℝ := 1/2+h/(p*L)
  have hθ : 1/2<θ := by dsimp [θ]; linarith [div_pos hh hpl]
  have hθa : θ-1/2<displacement := by
    have hd : h/(p*L)<displacement := (div_lt_iff₀ hpl).2 (by simpa [mul_comm] using hha)
    dsimp [θ]; linarith
  obtain ⟨ρ,hρ,hr⟩ := exists_right_zero_of_lt_displacement hθ.le hθa
  obtain ⟨b,hb,hbρ⟩ := exists_between (hθ.trans hr)
  obtain ⟨d,hd,hAvoid⟩ := countRich_twist_selection _ b |ρ.im|
    (fun d hd => hd.1) hG hb (abs_nonneg _)
  obtain ⟨hd,C,hC,hu⟩ := hd
  have hrate : h<p*L*(ρ.re-1/2) := by
    have hm : h/(p*L)<ρ.re-1/2 := by dsimp [θ] at hr; linarith
    have hh' := (div_lt_iff₀ hpl).1 hm
    simpa [mul_comm] using hh'
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (eventual_general_weighted_energy_growth_of_right_zero hd hb hbρ hρ hAvoid hp hL hh hrate)
  obtain ⟨B',hB'⟩ := eventual_strict_power_gap h κ C hκh
  obtain ⟨Y,hY,hYU⟩ := hu (max B B')
  have hlate : max B B'≤Y := (le_max_left _ _).trans hY
  exact (not_lt_of_ge ((hB Y ((le_max_left _ _).trans hlate)).trans hYU))
    (hB' Y ((le_max_right _ _).trans hlate))

theorem displacement_le_of_countRich_good (κ : ℝ) (hκ : 0≤κ)
    (hG : CountRich {d | Good κ d}) : displacement≤κ/3 := by
  have heq : {d | Good κ d} = {d | GeneralGood 2 (3/2) κ d} := by
    ext d
    constructor
    · rintro ⟨hd,C,hC,hu⟩
      refine ⟨hd,C,hC,fun B => ?_⟩
      obtain ⟨Y,hY,h⟩ := hu B
      exact ⟨Y,hY,by rwa [generalWeightedEnergy_two_three_halves d Y ((le_max_right _ _).trans hY)]⟩
    · rintro ⟨hd,C,hC,hu⟩
      refine ⟨hd,C,hC,fun B => ?_⟩
      obtain ⟨Y,hY,h⟩ := hu B
      rw [generalWeightedEnergy_two_three_halves d Y ((le_max_right _ _).trans hY)] at h
      exact ⟨Y,hY,h⟩
  rw [heq] at hG
  have h := general_weighted_displacement_le_of_countRich_good 2 (3/2) κ
    (by norm_num) (by norm_num) hκ hG
  norm_num at h
  exact h

theorem rh_of_countRich_supplier (hs : countRich_good_supplier_target) : RiemannHypothesis := by
  apply displacement_zero_iff_stock_rh.mp
  apply le_antisymm ?_ displacement_nonneg
  by_contra hn
  have ha : 0<displacement := lt_of_not_ge hn
  have h := displacement_le_of_countRich_good displacement ha.le (hs displacement ha)
  linarith

theorem rh_of_countRich_cofinal_exponents (κ : ℕ → ℝ)
    (hpos : ∀ i, 0<κ i) (hlim : Tendsto κ atTop (𝓝 0))
    (hs : ∀ i, CountRich {d | Good (κ i) d}) : RiemannHypothesis := by
  apply displacement_zero_iff_stock_rh.mp
  apply le_antisymm ?_ displacement_nonneg
  by_contra hn
  have ha : 0<displacement := lt_of_not_ge hn
  obtain ⟨i,hi⟩ := (hlim.eventually (Iio_mem_nhds ha)).exists
  have h := displacement_le_of_countRich_good (κ i) (hpos i).le (hs i)
  change κ i < displacement at hi
  linarith

end Zeta23.Step4Compression.Weighted.S1
