import Zeta23Arithmetic.Research.Step4Compression.Continuation.FixedPrimePopulation
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorResidueCancellation

/-! Count primes separately at each tolerance in the signed residue formula. -/

noncomputable section
open Complex DirichletCharacter Filter Set
open scoped Topology
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1 Zeta23.Step4Compression.Weighted.S2

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Outside the seven-eighths strip, every participating occurrence is absent. -/
theorem weightedResidue_zero_of_seven_eighths_lt (hNV : SevenEighthsNonvanishing)
    (d : Nat.Primes) {ρ : ℂ} (hρ : 7/8 < ρ.re) : weightedResidue d ρ = 0 := by
  by_cases h1 : ρ.re < 1
  · rw [← primeError_occurrences_at]
    apply Finset.sum_eq_zero
    intro χ _
    apply Finset.sum_eq_zero
    intro k _
    let j : PrimeErrorZeroOccurrence d := ⟨⟨ρ, by linarith, h1⟩, χ, k⟩
    exact ((not_lt_of_ge (primeError_zero_strip_of_seven_eighths hNV d j).2) hρ).elim
  · exact weightedResidue_eq_zero_of_one_le_re d (le_of_not_gt h1)

/-- The arithmetic condition at one location counts zeros with their analytic
multiplicities, summing over the same character group on both sides. -/
def MatchingCharacterOrders (d : Nat.Primes) (ρ : ℂ) : Prop :=
  (∑ χ : DirichletCharacter ℂ 18480, analyticOrderNatAt (entireL χ) ρ) =
    ∑ χ : DirichletCharacter ℂ 18480, analyticOrderNatAt (entireL (quadTwist χ (d : ℕ))) ρ

/-- The good primes may depend on the tolerance. The right edge is included. -/
def CountRichMatchingOrders (s : ℝ) : Prop :=
  CountRich {d : Nat.Primes | AllowedPrime d ∧ ∀ ρ : ℂ,
    1/2 + s < ρ.re → ρ.re ≤ 7/8 → MatchingCharacterOrders d ρ}

/-- At each positive tolerance, count a possibly different population of primes
for which the total twisted and untwisted orders agree in the remaining strip.
The resulting four conclusions keep their original prime and window quantifiers. -/
theorem full_populations_of_countRich_matching_orders (hNV : SevenEighthsNonvanishing)
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i) (hlim : Tendsto s atTop (𝓝 0))
    (hmatch : ∀ i, CountRichMatchingOrders (s i)) :
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
      selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target := by
  apply population_of_countRich_fixedPrime_error s hs hlim
  intro i
  apply m26_countRich_mono (hA := hmatch i)
  rintro d ⟨hd, orders⟩
  have cancel (ρ : ℂ) (hρ : 1/2 + s i < ρ.re) : weightedResidue d ρ = 0 := by
    by_cases hstrip : ρ.re ≤ 7/8
    · have hord := orders ρ hρ hstrip
      unfold MatchingCharacterOrders at hord
      have heq := congrArg (fun n : ℕ => (n : ℂ)) hord
      simp only [Nat.cast_sum] at heq
      simp only [weightedResidue, Finset.sum_sub_distrib, heq, sub_self, zero_div]
    · exact weightedResidue_zero_of_seven_eighths_lt hNV d (lt_of_not_ge hstrip)
  obtain ⟨K, hK, bound⟩ := primeError_bound_of_weighted_residue_cancellation hNV d hd
    (θ := 1/2 + s i) (by linarith [hs i]) cancel
  refine ⟨hd, K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [show 1/2 + s i - 1 = s i - 1/2 by ring] using (le_abs_self _).trans (bound x hx)

/-- If any untwisted character has a zero at ρ to the right of one half,
the allowed primes with matching total orders there satisfy a power-saving
counting bound. The twist density bound is used only up to the height |Im ρ|. -/
theorem powerSaving_matching_orders_at_untwisted_zero {ρ : ℂ} (hr : 1/2 < ρ.re)
    (χ : DirichletCharacter ℂ 18480) (hz : entireL χ ρ = 0) :
    PowerSavingCount {d : Nat.Primes | AllowedPrime d ∧ MatchingCharacterOrders d ρ} := by
  classical
  have sub : {d : Nat.Primes | AllowedPrime d ∧ MatchingCharacterOrders d ρ} ⊆
      Bad ρ.re |ρ.im| := by
    rintro d ⟨hd, orders⟩
    refine ⟨hd, fun avoid => ?_⟩
    have ht (ξ : DirichletCharacter ℂ 18480) :
        analyticOrderNatAt (entireL (quadTwist ξ (d : ℕ))) ρ = 0 :=
      (tendsto_sub_mul_logDeriv_entireL _).1.mpr (avoid ξ ρ le_rfl le_rfl)
    have hu : 0 < analyticOrderNatAt (entireL χ) ρ := by
      apply Nat.pos_of_ne_zero
      exact fun he => ((tendsto_sub_mul_logDeriv_entireL χ).1.mp he) hz
    have hsum := hu.trans_le (Finset.single_le_sum
      (f := fun ξ : DirichletCharacter ℂ 18480 => analyticOrderNatAt (entireL ξ) ρ)
      (fun ξ _ => Nat.zero_le _) (Finset.mem_univ χ))
    exact hsum.ne' (by simpa only [MatchingCharacterOrders, ht, Finset.sum_const_zero] using orders)
  obtain ⟨η, hη, hη1, C, hC, X₀, upper⟩ := bad_count_power_saving ρ.re |ρ.im| hr (abs_nonneg _)
  refine ⟨η, hη, hη1, C, hC, X₀, fun X hX => ?_⟩
  exact (Nat.cast_le.mpr (primeCountBelow_mono sub X)).trans (upper X hX)

/-- The matching-order condition on a null sequence forces *every* untwisted
character at modulus 18480 to be zero-free to the right of one half. -/
theorem untwisted_nonvanishing_of_countRich_matching_orders (hNV : SevenEighthsNonvanishing)
    (s : ℕ → ℝ) (hlim : Tendsto s atTop (𝓝 0))
    (hmatch : ∀ i, CountRichMatchingOrders (s i))
    (χ : DirichletCharacter ℂ 18480) {ρ : ℂ} (hr : 1/2 < ρ.re) : entireL χ ρ ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ ρ.re
  · exact entireL_ne_zero χ h1 hz
  have hpos : 0 < analyticOrderNatAt (entireL χ) ρ := by
    apply Nat.pos_of_ne_zero
    exact fun he => ((tendsto_sub_mul_logDeriv_entireL χ).1.mp he) hz
  have hstrip := (primeError_character_order_strip hNV χ (by linarith : 0 < ρ.re)
    (lt_of_not_ge h1) ⟨0, hpos⟩).2
  obtain ⟨i, hi⟩ := (hlim.eventually (Iio_mem_nhds (by linarith : 0 < ρ.re - 1/2))).exists
  change s i < ρ.re - 1/2 at hi
  let G := {d : Nat.Primes | AllowedPrime d ∧ MatchingCharacterOrders d ρ}
  have rich : CountRich G := by
    apply m26_countRich_mono (hA := hmatch i)
    rintro d ⟨hd, orders⟩
    exact ⟨hd, orders ρ (by linarith) hstrip⟩
  obtain ⟨_, member, absent⟩ := countRich_not_subset_power_saving G G rich
    (powerSaving_matching_orders_at_untwisted_zero hr χ hz)
  exact absent member

end Zeta23Arithmetic.Research.Step4Compression.Continuation
