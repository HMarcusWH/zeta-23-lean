import Zeta23.Step4Compression.Common.Definitions

namespace Zeta23.Step4Compression.Weighted.S1
open Zeta23.Step4Compression.Common Filter Real
open scoped Topology

theorem primeCountBelow_mono {G B : Set Nat.Primes} (h : G ⊆ B) (X : ℕ) :
    primeCountBelow G X ≤ primeCountBelow B X := by
  classical
  unfold primeCountBelow
  apply Finset.card_le_card
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hn₁, p, hp, hpG⟩
  exact Finset.mem_filter.mpr ⟨hn₁, p, hp, h hpG⟩

theorem countRich_not_subset_power_saving (G B : Set Nat.Primes)
    (hG : CountRich G) (hB : PowerSavingCount B) : ∃ d ∈ G, d ∉ B := by
  obtain ⟨η, hη, hη1, C, hC, X₀, hupper⟩ := hB
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hη2).eventually_ge_atTop (C + 1))
  obtain ⟨N, hN⟩ := exists_nat_ge Y
  obtain ⟨X, hX, hcount⟩ := hG (η / 2) hη2 (by linarith) (max X₀ N)
  have hlate : max X₀ N ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < (X : ℝ) := by
    have htwo : 2 ≤ X := (le_max_right _ _).trans hX
    exact_mod_cast (show 0 < X by omega)
  have hcast : (N : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast ((le_max_right X₀ N).trans hlate)
  have hc : C < (X : ℝ) ^ (η / 2) := by
    have := hY (X : ℝ) (hN.trans hcast)
    linarith
  have hpow : C * (X : ℝ) ^ (1 - η) < (X : ℝ) ^ (1 - η / 2) := by
    calc
      _ < (X : ℝ) ^ (η / 2) * (X : ℝ) ^ (1 - η) :=
        mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hX0 _)
      _ = _ := by rw [← Real.rpow_add hX0]; congr 1; ring
  by_contra hn
  have hsub : G ⊆ B := by
    intro p hp
    by_contra hpn
    exact hn ⟨p, hp, hpn⟩
  have hmono : (primeCountBelow G X : ℝ) ≤ primeCountBelow B X := by
    exact_mod_cast primeCountBelow_mono hsub X
  have hu := hupper X ((le_max_left X₀ N).trans hlate)
  exact (not_lt_of_ge ((hcount.trans hmono).trans hu)) hpow

end Zeta23.Step4Compression.Weighted.S1
