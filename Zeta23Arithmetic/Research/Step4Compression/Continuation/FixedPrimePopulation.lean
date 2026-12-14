import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26Downstream

/-! Prime populations and fixed-prime one-sided bounds. All constants and
eventual thresholds below may depend on the prime and the rate. The source of
the fixed-prime error bounds in the last two implications is left explicit. -/

noncomputable section
open Filter Set
open scoped Topology
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted
open Zeta23.Step4Compression.Weighted.S1 Zeta23.Step4Compression.Weighted.S2

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

private theorem allowed_massInf_of_summable_exceptions (P : Nat.Primes → Prop)
    (hbad : Summable (MassWeight {d | AllowedPrime d ∧ ¬ P d})) :
    MassInf {d | AllowedPrime d ∧ P d} := by
  classical
  intro hgood
  apply m26_allowed_massInf
  refine (hgood.add hbad).congr ?_
  intro d
  by_cases ha : AllowedPrime d <;> by_cases hp : P d <;> simp [MassWeight, ha, hp]

/-- The allowed primes that avoid every specified twist zero in the same
rectangle retain divergent log-weighted prime mass. -/
theorem twistAvoid_massInf (b T : ℝ) (hb : 1 / 2 < b) (hT : 0 ≤ T) :
    MassInf {d | AllowedPrime d ∧ TwistsAvoid d b T} := by
  apply allowed_massInf_of_summable_exceptions
  change Summable (MassWeight (Bad b T))
  by_contra hn
  have hr := massInf_implies_countRich (Bad b T) hn
  obtain ⟨d, hd, hnd⟩ := countRich_not_subset_power_saving (Bad b T) (Bad b T)
    hr (bad_count_power_saving b T hb hT)
  exact hnd hd

/-- Apply the complete-window integral only after fixing the prime. -/
private theorem good_of_fixed_upper (d : Nat.Primes) (hd : AllowedPrime d)
    (s κ : ℝ) (hs : 0 < s) (hκ : 3 * s ≤ κ)
    (hupper : ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (s - 1 / 2)) :
    Good κ d := by
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (energy_upper_of_pointwise_premise d hd s hs hupper)
  refine ⟨hd, 1 / (2 * s), by positivity, fun B => ?_⟩
  let Y := max (max B 2) B₀
  have hY : max B 2 ≤ Y := le_max_left _ _
  have hY1 : 1 ≤ Y := by linarith [(le_max_right B (2 : ℝ)).trans hY]
  refine ⟨Y, hY, ?_⟩
  calc
    _ ≤ Y ^ (3 * s) / (2 * s) := hB₀ Y (le_max_right _ _)
    _ ≤ Y ^ κ / (2 * s) := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hY1 hκ) (by positivity)
    _ = _ := by ring

/-- Selecting a prime on a slightly wider zero-free rectangle gives the
cofinal S1 energy bound for that very prime. -/
theorem selected_cofinal_of_selected_pointwise
    (upper : selected_prime_pointwise_supplier_target) : selected_prime_cofinal_supplier_target := by
  intro κ b T hκ hb hT
  let t := min (κ / 4) (min ((b - 1 / 2) / 2) (1 / 4 : ℝ))
  have ht : 0 < t := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
  have htk : t ≤ κ / 4 := min_le_left _ _
  have hκt : 3 * t ≤ κ := by linarith
  have htmin : t ≤ min ((b - 1 / 2) / 2) (1 / 4 : ℝ) := min_le_right _ _
  have hbt : 1 / 2 + t ≤ b := by linarith [htmin.trans (min_le_left _ _)]
  have ht1 : 1 / 2 + t < 1 := by linarith [htmin.trans (min_le_right _ _)]
  obtain ⟨d, hd, havoid, hu⟩ := upper (1 / 2 + t) T (by linarith) ht1 hT
  refine ⟨d, hd, fun ξ z hz hi => havoid ξ z (hbt.trans hz) hi, ?_⟩
  apply good_of_fixed_upper d hd t κ ht hκt
  simpa only [show (1 / 2 + t - 1 : ℝ) = t - 1 / 2 by ring] using hu

/-- A rich population at each rate on a null sequence suffices. No prime
needs to belong to every population. The amplitude is absorbed at a strictly
larger exponent before imposing the selected-prime unit-amplitude target. -/
theorem population_of_countRich_fixedPrime_error
    (s : ℕ → ℝ) (_hpos : ∀ i, 0 < s i) (hlim : Tendsto s atTop (𝓝 0))
    (hrich : ∀ i, CountRich {d | AllowedPrime d ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ C * x ^ (s i - 1 / 2)}) :
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
      selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target := by
  have normalized (t : ℝ) (ht : 0 < t) : CountRich {d | AllowedPrime d ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ x ^ (t - 1 / 2)} := by
    obtain ⟨i, hi⟩ := (hlim.eventually (Iio_mem_nhds ht)).exists
    change s i < t at hi
    apply m26_countRich_mono (hA := hrich i)
    rintro d ⟨hd, C, _, hu⟩
    obtain ⟨B, hB⟩ := eventual_strict_power_gap (t - 1 / 2) (s i - 1 / 2) C (by linarith)
    refine ⟨hd, ?_⟩
    filter_upwards [hu, eventually_ge_atTop B] with x hx hxB
    exact hx.trans (hB x hxB).le
  have good : countRich_good_supplier_target := by
    intro κ hκ
    have ht : 0 < κ / 3 := by positivity
    apply m26_countRich_mono (hA := normalized (κ / 3) ht)
    rintro d ⟨hd, hu⟩
    exact good_of_fixed_upper d hd (κ / 3) κ ht (by linarith) hu
  have upper : selected_prime_pointwise_supplier_target := by
    intro β T hb _ hT
    obtain ⟨d, ⟨hd, hu⟩, havoid⟩ := countRich_twist_selection
      {d | AllowedPrime d ∧ ∀ᶠ x : ℝ in atTop,
        primeError (d : ℕ) 18480 x ≤ x ^ (β - 1 / 2 - 1 / 2)} β T
      (fun d hd => hd.1) (normalized (β - 1 / 2) (by linarith)) hb hT
    exact ⟨d, hd, havoid, by
      simpa only [show (β - 1 / 2 - 1 / 2 : ℝ) = β - 1 by ring] using hu⟩
  exact ⟨good, m26_null_sequence_of_all_exponents good, selected_cofinal_of_selected_pointwise upper,
    upper⟩

/-- It suffices, for each rate separately, to bound the total log-weighted
mass of allowed primes that fail to have a fixed-prime eventual error bound. -/
theorem population_of_summable_fixedPrime_exceptions
    (s : ℕ → ℝ) (hpos : ∀ i, 0 < s i) (hlim : Tendsto s atTop (𝓝 0))
    (hbad : ∀ i, Summable (MassWeight {d | AllowedPrime d ∧ ¬ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, primeError (d : ℕ) 18480 x ≤ C * x ^ (s i - 1 / 2)})) :
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
      selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target := by
  apply population_of_countRich_fixedPrime_error s hpos hlim
  intro i
  exact massInf_implies_countRich _ (allowed_massInf_of_summable_exceptions _ (hbad i))

end Zeta23Arithmetic.Research.Step4Compression.Continuation
