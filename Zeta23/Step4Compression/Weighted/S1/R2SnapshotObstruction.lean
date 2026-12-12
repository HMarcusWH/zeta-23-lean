import Zeta23.Step4Compression.Weighted.S1.R2CharacterEnergyObstruction
import Zeta23.Step4Compression.Weighted.S1.FiniteHorizonExceptions

/-!
# Actual energy snapshots in the presence of an untwisted zero

An untwisted character zero to the right of one half forces power-saving
good-prime populations below its energy threshold. The complementary actual
nongood primes have divergent logarithmic mass. Every finite set of these
primes eventually persists in every sufficiently late energy snapshot.

The conclusion is divergence along every pair of cofinal cutoff schedules,
not only failure of a uniform bound along some chosen subsequence. Neither
schedule, nor the snapshots themselves, is assumed monotone. Amplitudes are
fixed functions of the prime before the observation index.
-/

noncomputable section
open Filter Set Finset Complex DirichletCharacter
open scoped BigOperators Topology
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common

namespace Zeta23.Step4Compression.Weighted.S1.R2SnapshotObstruction

/-- Nonsummable persistent nonnegative mass eventually exceeds every bound.
This finite-subsum argument does not exchange an infinite sum and a limit. -/
private theorem persistent_mass_tendsto
    {α : Type*} (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (P : Set α) (snapshots : ℕ → Finset α)
    (hdiv : ¬ Summable (P.indicator w))
    (hpersist : ∀ a ∈ P, ∀ᶠ n : ℕ in atTop, a ∈ snapshots n) :
    Tendsto (fun n => ∑ a ∈ snapshots n, w a) atTop atTop := by
  classical
  have hnonneg : ∀ a, 0 ≤ P.indicator w a := by
    intro a
    by_cases ha : a ∈ P
    · simpa only [Set.indicator_of_mem ha] using hw a
    · simp only [Set.indicator_of_notMem ha, le_refl]
  have hfinite (s : Finset α) :
      ∀ᶠ n : ℕ in atTop, ∀ a ∈ s, a ∈ P → a ∈ snapshots n := by
    induction s using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (by simp)
    | @insert a s ha ih =>
      have hthis : ∀ᶠ n : ℕ in atTop, a ∈ P → a ∈ snapshots n := by
        by_cases hP : a ∈ P
        · exact (hpersist a hP).mono (fun n hn _ => hn)
        · exact Filter.Eventually.of_forall (fun _ h => (hP h).elim)
      filter_upwards [ih, hthis] with n hn hna
      intro c hc hP
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hna hP
      · exact hn c hc hP
  apply Filter.tendsto_atTop.2
  intro K
  have hex : ∃ s : Finset α, K < ∑ a ∈ s, P.indicator w a := by
    by_contra hn
    push_neg at hn
    apply hdiv
    exact summable_of_sum_le hnonneg (c := K) hn
  obtain ⟨s, hs⟩ := hex
  filter_upwards [hfinite s] with n hn
  have hsub : s.filter (fun a => a ∈ P) ⊆ snapshots n := by
    intro a ha
    obtain ⟨has, haP⟩ := Finset.mem_filter.mp ha
    exact hn a has haP
  calc
    K ≤ ∑ a ∈ s, P.indicator w a := hs.le
    _ = ∑ a ∈ s.filter (fun a => a ∈ P), w a := by
      simp only [Finset.sum_filter, Set.indicator]
    _ ≤ ∑ a ∈ snapshots n, w a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hw a)

/-- Actual allowed primes failing Good have divergent log-weighted mass.
Only MassInf-to-CountRich is used; its converse is not assumed. -/
theorem nongood_massInf_of_untwisted_zero
    (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hκ : 0 ≤ κ) (hgap : κ < 3 * (ρ.re - 1 / 2)) :
    MassInf {d : Nat.Primes | AllowedPrime d ∧ ¬ Good κ d} := by
  intro hbad
  have hgood : CountRich {d : Nat.Primes | Good κ d} :=
    massInf_implies_countRich _ (massInf_good_of_summable_not_good κ hbad)
  have hsave := R2CharacterEnergyObstruction.powerSaving_good_of_untwisted_zero
    χ hz hb hbρ hκ hgap
  obtain ⟨d, hd, hnd⟩ := countRich_not_subset_power_saving
    {d : Nat.Primes | Good κ d} {d : Nat.Primes | Good κ d} hgood hsave
  exact hnd hd

/-- Every cofinal observation schedule sees divergent actual bad-energy mass.
Each amplitude A d is fixed before the observation index n. -/
theorem energyBadSnapshot_mass_tendsto_atTop_of_untwisted_zero
    (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hκ : 0 ≤ κ) (hgap : κ < 3 * (ρ.re - 1 / 2))
    (A : Nat.Primes → ℝ) (hA : ∀ d, AllowedPrime d → 0 < A d)
    (X : ℕ → ℕ) (Y : ℕ → ℝ)
    (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop) :
    Tendsto
      (fun n => ∑ d ∈ energyBadSnapshot κ A (X n) (Y n),
        Real.log (d.1 : ℝ) / d.1) atTop atTop := by
  classical
  let w : Nat.Primes → ℝ := fun d => Real.log (d.1 : ℝ) / d.1
  let P : Set Nat.Primes := {d | AllowedPrime d ∧ ¬ Good κ d}
  have hw (d : Nat.Primes) : 0 ≤ w d := by
    have hd1 : (1 : ℝ) ≤ d.1 := by exact_mod_cast d.property.one_lt.le
    exact div_nonneg (Real.log_nonneg hd1) (Nat.cast_nonneg _)
  have hdiv : ¬ Summable (P.indicator w) := by
    simpa only [MassInf, MassWeight, Set.indicator, Set.mem_setOf_eq, P, w] using
      nongood_massInf_of_untwisted_zero χ hz hb hbρ hκ hgap
  have hpersist (d : Nat.Primes) (hd : d ∈ P) :
      ∀ᶠ n : ℕ in atTop, d ∈ energyBadSnapshot κ A (X n) (Y n) := by
    have hx : ∀ᶠ n : ℕ in atTop, d.1 ≤ X n :=
      hX.eventually (eventually_ge_atTop d.1)
    have hy := hY.eventually
      (eventually_energy_gt_of_not_good κ d hd.1 hd.2 (A d) (hA d hd.1))
    filter_upwards [hx, hy] with n hxn hyn
    exact (mem_energyBadSnapshot d κ A (X n) (Y n)).mpr ⟨hxn, hd.1, hyn⟩
  exact persistent_mass_tendsto w hw P
    (fun n => energyBadSnapshot κ A (X n) (Y n)) hdiv hpersist

/-- The prior bounded-snapshot supplier cannot hold below this zero's energy
threshold, for any fixed amplitudes and any cofinal cutoff schedules. -/
theorem no_bounded_energy_snapshots_of_untwisted_zero
    (χ : DirichletCharacter ℂ 18480) {b κ : ℝ} {ρ : ℂ}
    (hz : entireL χ ρ = 0) (hb : 1 / 2 < b) (hbρ : b < ρ.re)
    (hκ : 0 ≤ κ) (hgap : κ < 3 * (ρ.re - 1 / 2))
    (A : Nat.Primes → ℝ) (hA : ∀ d, AllowedPrime d → 0 < A d)
    (X : ℕ → ℕ) (Y : ℕ → ℝ)
    (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop) :
    ¬ ∃ K : ℝ, ∀ n,
      ∑ d ∈ energyBadSnapshot κ A (X n) (Y n),
        Real.log (d.1 : ℝ) / d.1 ≤ K := by
  rintro ⟨K, hbound⟩
  exact (nongood_massInf_of_untwisted_zero χ hz hb hbρ hκ hgap)
    (summable_not_good_of_bounded_energy_snapshots κ A hA X Y hX hY K hbound)

end Zeta23.Step4Compression.Weighted.S1.R2SnapshotObstruction
