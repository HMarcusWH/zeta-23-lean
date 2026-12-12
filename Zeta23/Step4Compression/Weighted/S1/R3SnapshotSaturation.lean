import Zeta23.Step4Compression.Weighted.S1.R2CharacterEnergyObstruction
import Zeta23.Step4Compression.Weighted.S1.FiniteHorizonExceptions

/-!
# Finite-cutoff saturation of actual energy snapshots

The Round 2 obstruction gives eventual failure at each fixed avoided prime.
Here a single horizon is obtained for each finite prime cutoff. This yields
a power-saving upper bound on the number of primes passing each sufficiently
late actual energy snapshot, rather than only on the cofinal Good population.

The horizon is chosen after the prime cutoff and the fixed amplitude function.
No growth bound on that horizon is asserted. In particular these results do
not control the normalized fraction along arbitrary cofinal schedule pairs.
The arithmetic lower and signed-pole inputs are retained from Round 2; no
independent upper, residue cancellation, RH or GRH premise is introduced.
-/

noncomputable section
open Complex DirichletCharacter Filter Finset
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common

namespace Zeta23.Step4Compression.Weighted.S1.R3SnapshotSaturation

/-- At a fixed prime cutoff, every avoided prime is in every sufficiently
late actual bad-energy snapshot. Only a finite maximum of thresholds is used. -/
theorem finite_cutoff_saturation_of_untwisted_zero
    (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hκ : 0 ≤ κ) (hgap : κ < 3 * (ρ.re - 1 / 2))
    (A : Nat.Primes → ℝ) (hA : ∀ d, AllowedPrime d → 0 < A d) :
    ∃ H : ℕ → ℝ, (∀ X, max (X : ℝ) 2 ≤ H X) ∧
      ∀ (X : ℕ) (Y : ℝ), H X ≤ Y →
        ∀ d : Nat.Primes, (d : ℕ) ≤ X → AllowedPrime d →
          TwistsAvoid d b |ρ.im| → d ∈ energyBadSnapshot κ A X Y := by
  classical
  have hfinite (s : Finset Nat.Primes) :
      ∀ᶠ Y : ℝ in atTop, ∀ d ∈ s, AllowedPrime d →
        TwistsAvoid d b |ρ.im| → A d * Y ^ κ < weightedEnergy d Y := by
    induction s using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (by simp)
    | @insert d s hds ih =>
      have hthis : ∀ᶠ Y : ℝ in atTop, AllowedPrime d →
          TwistsAvoid d b |ρ.im| → A d * Y ^ κ < weightedEnergy d Y := by
        by_cases hd : AllowedPrime d
        · by_cases ha : TwistsAvoid d b |ρ.im|
          · have hn := R2CharacterEnergyObstruction.not_good_of_untwisted_zero
              hd χ hz hb hbρ ha hκ hgap
            exact (eventually_energy_gt_of_not_good κ d hd hn (A d) (hA d hd)).mono
              (fun Y hY _ _ => hY)
          · exact Filter.Eventually.of_forall (fun _ _ h => (ha h).elim)
        · exact Filter.Eventually.of_forall (fun _ h _ => (hd h).elim)
      filter_upwards [ih, hthis] with Y hs hd
      intro e he hae havoid
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hd hae havoid
      · exact hs e he hae havoid
  have hcut (X : ℕ) : ∃ B : ℝ, ∀ Y : ℝ, B ≤ Y →
      ∀ d ∈ finitePrimeLabels X, AllowedPrime d → TwistsAvoid d b |ρ.im| →
        A d * Y ^ κ < weightedEnergy d Y :=
    eventually_atTop.mp (hfinite (finitePrimeLabels X))
  choose B hB using hcut
  refine ⟨fun X => max (max (X : ℝ) 2) (B X), fun X => le_max_left _ _, ?_⟩
  intro X Y hY d hdX hd havoid
  apply (mem_energyBadSnapshot d κ A X Y).mpr
  exact ⟨hdX, hd, hB X Y ((le_max_right _ _).trans hY) d
    ((mem_finitePrimeLabels d X).mpr hdX) hd havoid⟩

/-- Under the same zero obstruction, the number of allowed primes passing
an actual snapshot has a power-saving upper after each fixed cutoff's horizon.
The savings and coefficient are uniform in X and Y; the horizon is not. -/
theorem snapshot_good_power_saving_of_untwisted_zero
    (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hκ : 0 ≤ κ) (hgap : κ < 3 * (ρ.re - 1 / 2))
    (A : Nat.Primes → ℝ) (hA : ∀ d, AllowedPrime d → 0 < A d) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ,
      ∀ X ≥ X₀, ∀ᶠ Y : ℝ in atTop,
        (primeCountBelow
          {d : Nat.Primes | AllowedPrime d ∧ weightedEnergy d Y ≤ A d * Y ^ κ}
          X : ℝ) ≤ C * (X : ℝ) ^ (1 - η) := by
  classical
  obtain ⟨H, _, hSat⟩ := finite_cutoff_saturation_of_untwisted_zero
    χ hz hb hbρ hκ hgap A hA
  obtain ⟨η, hη, hη1, C, hC, X₀, hcount⟩ :=
    bad_count_power_saving b |ρ.im| hb (abs_nonneg _)
  refine ⟨η, hη, hη1, C, hC, X₀, fun X hX => ?_⟩
  filter_upwards [eventually_ge_atTop (H X)] with Y hY
  have hsubcount :
      primeCountBelow
        {d : Nat.Primes | AllowedPrime d ∧ weightedEnergy d Y ≤ A d * Y ^ κ} X ≤
      primeCountBelow (Bad b |ρ.im|) X := by
    unfold primeCountBelow
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hnRange, d, hdn, hd⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnRange, d, hdn, hd.1, ?_⟩
    intro havoid
    have hdX : (d : ℕ) ≤ X := by
      rw [hdn]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hnRange)
    have hs := (mem_energyBadSnapshot d κ A X Y).mp
      (hSat X Y hY d hdX hd.1 havoid)
    exact (not_lt_of_ge hd.2) hs.2.2
  exact (Nat.cast_le.mpr hsubcount).trans (hcount X hX)

end Zeta23.Step4Compression.Weighted.S1.R3SnapshotSaturation
