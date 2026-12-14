import Zeta23.Step4Compression.Weighted.S1.SupplierReductions

/-!
# Removing power-saving exceptional populations

The exact cofinal exponent-one definition of `CountRich` is stable under
deleting any population with `PowerSavingCount`. Applied to the genuine twist
exceptional set, this preserves a whole count-rich population of good primes
at every exponent for which the input population estimate is available.
-/

noncomputable section
open Set
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common

namespace Zeta23.Step4Compression.Weighted.S1

/-- Failure of the cofinal counting lower bounds gives a uniform power-saving
upper bound, with coefficient one after a suitable natural threshold. -/
theorem powerSavingCount_of_not_countRich (G : Set Nat.Primes)
    (hG : ¬ CountRich G) : PowerSavingCount G := by
  unfold CountRich at hG
  push_neg at hG
  obtain ⟨ε, hε, hε1, B, hB⟩ := hG
  refine ⟨ε, hε, hε1, 1, zero_lt_one, max B 2, fun X hX => ?_⟩
  simpa only [one_mul] using (hB X hX).le

/-- `CountRich` is precisely the absence of a power-saving counting bound;
this equivalence makes no assertion about logarithmic prime mass. -/
theorem countRich_iff_not_powerSavingCount (G : Set Nat.Primes) :
    CountRich G ↔ ¬ PowerSavingCount G := by
  constructor
  · intro hG hPower
    obtain ⟨d, hd, hnd⟩ := countRich_not_subset_power_saving G G hG hPower
    exact hnd hd
  · intro hNoPower
    by_contra hNotRich
    exact hNoPower (powerSavingCount_of_not_countRich G hNotRich)

/-- The finite cutoffs count distinct natural prime labels, so the count of
a union is at most the sum of the two counts. -/
theorem primeCountBelow_union_le (G H : Set Nat.Primes) (X : ℕ) :
    primeCountBelow (G ∪ H) X ≤ primeCountBelow G X + primeCountBelow H X := by
  classical
  let cut (K : Set Nat.Primes) : Finset ℕ :=
    (Finset.range (X + 1)).filter (fun n => ∃ p : Nat.Primes, (p : ℕ) = n ∧ p ∈ K)
  have hsub : cut (G ∪ H) ⊆ cut G ∪ cut H := by
    intro n hn
    obtain ⟨hnRange, p, hpn, hp⟩ := Finset.mem_filter.mp hn
    rcases hp with hpG | hpH
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnRange, p, hpn, hpG⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hnRange, p, hpn, hpH⟩))
  change (cut (G ∪ H)).card ≤ (cut G).card + (cut H).card
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- A finite union retains the smaller of the two positive savings. -/
theorem powerSavingCount_union {G H : Set Nat.Primes}
    (hG : PowerSavingCount G) (hH : PowerSavingCount H) :
    PowerSavingCount (G ∪ H) := by
  obtain ⟨ηG, hηG, hηG1, CG, hCG, XG, hG⟩ := hG
  obtain ⟨ηH, hηH, hηH1, CH, hCH, XH, hH⟩ := hH
  let η : ℝ := min ηG ηH
  have hη : 0 < η := lt_min hηG hηH
  have hη1 : η < 1 := (min_le_left ηG ηH).trans_lt hηG1
  refine ⟨η, hη, hη1, CG + CH, add_pos hCG hCH, max (max XG XH) 2,
    fun X hX => ?_⟩
  have hXGH : max XG XH ≤ X := (le_max_left _ _).trans hX
  have hXG : XG ≤ X := (le_max_left XG XH).trans hXGH
  have hXH : XH ≤ X := (le_max_right XG XH).trans hXGH
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ (X : ℝ) := by
    exact_mod_cast (show 1 ≤ X by omega)
  have hpowG : (X : ℝ) ^ (1 - ηG) ≤ (X : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (sub_le_sub_left (min_le_left ηG ηH) 1)
  have hpowH : (X : ℝ) ^ (1 - ηH) ≤ (X : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (sub_le_sub_left (min_le_right ηG ηH) 1)
  have hcount : (primeCountBelow (G ∪ H) X : ℝ) ≤
      (primeCountBelow G X : ℝ) + (primeCountBelow H X : ℝ) := by
    exact_mod_cast primeCountBelow_union_le G H X
  calc
    _ ≤ (primeCountBelow G X : ℝ) + (primeCountBelow H X : ℝ) := hcount
    _ ≤ CG * (X : ℝ) ^ (1 - ηG) + CH * (X : ℝ) ^ (1 - ηH) :=
      add_le_add (hG X hXG) (hH X hXH)
    _ ≤ CG * (X : ℝ) ^ (1 - η) + CH * (X : ℝ) ^ (1 - η) :=
      add_le_add (mul_le_mul_of_nonneg_left hpowG hCG.le)
        (mul_le_mul_of_nonneg_left hpowH hCH.le)
    _ = (CG + CH) * (X : ℝ) ^ (1 - η) := by ring

/-- Deleting a power-saving exceptional set preserves cofinal exponent-one
counting. No divergent-mass converse is used. -/
theorem countRich_sdiff_of_powerSavingCount (G B : Set Nat.Primes)
    (hG : CountRich G) (hB : PowerSavingCount B) : CountRich (G \ B) := by
  by_contra hn
  have hUnion : PowerSavingCount ((G \ B) ∪ B) :=
    powerSavingCount_union (powerSavingCount_of_not_countRich (G \ B) hn) hB
  obtain ⟨d, hd, hnd⟩ := countRich_not_subset_power_saving G ((G \ B) ∪ B) hG hUnion
  apply hnd
  by_cases hdB : d ∈ B
  · exact Or.inr hdB
  · exact Or.inl ⟨hd, hdB⟩

/-- Finite-height twist avoidance preserves a count-rich good population at
each supplied exponent, with exactly the original fixed-prime `Good` property. -/
theorem countRich_good_twistsAvoid (κ b T : ℝ)
    (hG : CountRich {d | Good κ d}) (hb : 1 / 2 < b) (hT : 0 ≤ T) :
    CountRich {d | Good κ d ∧ TwistsAvoid d b T} := by
  apply countRich_mono_of_subset (G := {d | Good κ d} \ Bad b T) ?_
    (countRich_sdiff_of_powerSavingCount _ _ hG (bad_count_power_saving b T hb hT))
  rintro d ⟨hd, hnotBad⟩
  refine ⟨hd, ?_⟩
  by_contra havoid
  exact hnotBad ⟨hd.1, havoid⟩

end Zeta23.Step4Compression.Weighted.S1
