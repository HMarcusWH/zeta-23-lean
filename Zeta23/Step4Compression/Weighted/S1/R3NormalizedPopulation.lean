import Zeta23.Step4Compression.Common.R3FiniteRecurrence
import Zeta23.Step4Compression.Weighted.S1.FiniteHorizonExceptions

/-!
# Fixed-cutoff recurrent energy criteria

The energy is the assigned positive-part integral on the complete window
`[Y,Y^(3/2)]`. The positive amplitude is fixed per prime before every
observation. A finite prime cutoff is fixed before an arbitrarily late
observation is selected. This quantifier order is essential.

The counting criterion reaches the exact `CountRich` receiver directly.
The weighted criterion permits arbitrarily large bad mass: only the
recurrently retained mass at fixed cutoffs must be unbounded. Both are
conditional arithmetic reductions, not proofs of an independent supplier.
-/

noncomputable section
open Filter Set Finset
open scoped BigOperators Topology
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common

namespace Zeta23.Step4Compression.Weighted.S1

/-- At any one fixed cutoff, every sufficiently late energy-good snapshot
contains only primes satisfying the actual cofinal `Good` predicate. This is
eventual exclusion of nongood primes, not synchronization of Good witnesses.
-/
theorem eventually_energyGoodSnapshot_subset_good
    (κ : ℝ) (A : Nat.Primes → ℝ)
    (hA : ∀ d, AllowedPrime d → 0 < A d)
    (Y : ℕ → ℝ) (hY : Tendsto Y atTop atTop) (X : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : Nat.Primes,
      (d : ℕ) ≤ X → AllowedPrime d →
      weightedEnergy d (Y n) ≤ A d * (Y n) ^ κ → Good κ d := by
  classical
  have hfinite : ∀ᶠ n : ℕ in atTop, ∀ d ∈ finitePrimeLabels X,
      AllowedPrime d →
      weightedEnergy d (Y n) ≤ A d * (Y n) ^ κ → Good κ d := by
    apply (Filter.eventually_all_finset (finitePrimeLabels X)).2
    intro d _
    by_cases hg : Good κ d
    · exact Filter.Eventually.of_forall (fun _ _ _ => hg)
    · by_cases hd : AllowedPrime d
      · exact (hY.eventually
          (eventually_energy_gt_of_not_good κ d hd hg (A d) (hA d hd))).mono
          (fun _ hgt _ hle => (not_lt_of_ge hle hgt).elim)
      · exact Filter.Eventually.of_forall (fun _ h _ => (hd h).elim)
  exact hfinite.mono (fun n hn d hdX hd henergy =>
    hn d ((mem_finitePrimeLabels d X).2 hdX) hd henergy)

/-- Finite-cutoff snapshot counts need only recur arbitrarily late at each
chosen cutoff. A moving cutoff tied to the observation index does not satisfy
this premise. The conclusion is the literal original `CountRich` property.
-/
theorem countRich_good_of_recurrent_finite_counts
    (κ : ℝ) (A : Nat.Primes → ℝ)
    (hA : ∀ d, AllowedPrime d → 0 < A d)
    (Y : ℕ → ℝ) (hY : Tendsto Y atTop atTop)
    (hcount : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ B : ℕ,
      ∃ X : ℕ, max B 2 ≤ X ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        (X : ℝ) ^ (1 - ε) ≤
          (primeCountBelow {d : Nat.Primes |
            AllowedPrime d ∧ weightedEnergy d (Y n) ≤ A d * (Y n) ^ κ} X : ℝ)) :
    CountRich {d : Nat.Primes | Good κ d} := by
  classical
  intro ε hε hε1 B
  obtain ⟨X, hX, hrec⟩ := hcount ε hε hε1 B
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_energyGoodSnapshot_subset_good κ A hA Y hY X)
  obtain ⟨n, hn, hlarge⟩ := hrec N
  refine ⟨X, hX, hlarge.trans ?_⟩
  have hcard :
      primeCountBelow {d : Nat.Primes |
        AllowedPrime d ∧ weightedEnergy d (Y n) ≤ A d * (Y n) ^ κ} X ≤
      primeCountBelow {d : Nat.Primes | Good κ d} X := by
    unfold primeCountBelow
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hmRange, d, hdm, hd, he⟩ := Finset.mem_filter.mp hm
    have hdX : (d : ℕ) ≤ X := by
      rw [hdm]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmRange)
    exact Finset.mem_filter.mpr ⟨hmRange, d, hdm, hN n hn d hdX hd he⟩
  exact_mod_cast hcard

/-- Unbounded recurrent retained log-weight at fixed cutoffs gives divergent
mass of actual Good primes. Bad mass may itself diverge. In applications a
normalized estimate is sufficient if its retained mass, after multiplying
by the full allowed mass, satisfies the displayed unboundedness premise.
-/
theorem massInf_good_of_recurrent_finite_deficits
    (κ : ℝ) (A : Nat.Primes → ℝ)
    (hA : ∀ d, AllowedPrime d → 0 < A d)
    (Y : ℕ → ℝ) (hY : Tendsto Y atTop atTop)
    (hdeficit : ∀ M : ℝ, ∃ X : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      M < (∑ d ∈ finitePrimeLabels X,
          MassWeight {p : Nat.Primes | AllowedPrime p} d) -
        ∑ d ∈ energyBadSnapshot κ A X (Y n),
          Real.log (d.1 : ℝ) / d.1) :
    MassInf {d : Nat.Primes | Good κ d} := by
  classical
  intro hsum
  let w : Nat.Primes → ℝ := fun d => Real.log (d.1 : ℝ) / d.1
  let G : Set Nat.Primes := {d | Good κ d}
  let K : ℝ := ∑' d, MassWeight G d
  have hw (d : Nat.Primes) : 0 ≤ w d := by
    have hd1 : (1 : ℝ) ≤ d.1 := by exact_mod_cast d.property.one_lt.le
    exact div_nonneg (Real.log_nonneg hd1) (Nat.cast_nonneg _)
  have hnonneg (d : Nat.Primes) : 0 ≤ MassWeight G d := by
    by_cases hd : d ∈ G
    · simpa only [MassWeight, hd, if_true, w] using hw d
    · simp [MassWeight, hd]
  obtain ⟨X, hX⟩ := hdeficit (K + 1)
  let snapshots : ℕ → Finset Nat.Primes := fun n =>
    (finitePrimeLabels X).filter (fun d =>
      AllowedPrime d ∧ weightedEnergy d (Y n) ≤ A d * (Y n) ^ κ)
  have hsub (n : ℕ) : snapshots n ⊆ finitePrimeLabels X :=
    Finset.filter_subset _ _
  have hpersist (d : Nat.Primes) (_hdX : d ∈ finitePrimeLabels X)
      (hnot : d ∉ G) : ∀ᶠ n : ℕ in atTop, d ∉ snapshots n := by
    exact (eventually_energyGoodSnapshot_subset_good κ A hA Y hY X).mono
      (fun n hn hmem => by
        obtain ⟨hdX, hd, he⟩ := Finset.mem_filter.mp hmem
        exact hnot (hn d ((mem_finitePrimeLabels d X).1 hdX) hd he))
  have hsplit (n : ℕ) :
      (∑ d ∈ finitePrimeLabels X, MassWeight {p : Nat.Primes | AllowedPrime p} d) =
        (∑ d ∈ energyBadSnapshot κ A X (Y n), w d) +
          ∑ d ∈ snapshots n, w d := by
    simp only [energyBadSnapshot, snapshots, Finset.sum_filter, MassWeight,
      Set.mem_setOf_eq]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : AllowedPrime d
    · by_cases he : A d * (Y n) ^ κ < weightedEnergy d (Y n)
      · simp only [hd, he, true_and, if_true, not_le.mpr he, if_false,
          add_zero, w]
      · have he' : weightedEnergy d (Y n) ≤ A d * (Y n) ^ κ := le_of_not_gt he
        simp only [hd, he, he', true_and, if_true, if_false, zero_add, w]
    · simp only [hd, false_and, if_false, add_zero]
  have hrec : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ K + 1 ≤ ∑ d ∈ snapshots n, w d := by
    intro N
    obtain ⟨n, hn, hlarge⟩ := hX N
    refine ⟨n, hn, ?_⟩
    change K + 1 < _ - ∑ d ∈ energyBadSnapshot κ A X (Y n), w d at hlarge
    rw [hsplit n] at hlarge
    linarith
  have htransfer := recurrent_finite_weight_le_static_weight
    w hw (finitePrimeLabels X) G snapshots hsub hpersist (K + 1) hrec
  have hident : G.indicator w = MassWeight G := by
    funext d
    simp only [Set.indicator, MassWeight, w]
  rw [hident] at htransfer
  have hfinite : (∑ d ∈ finitePrimeLabels X, MassWeight G d) ≤ K :=
    Summable.sum_le_tsum (finitePrimeLabels X) (fun d _ => hnonneg d) hsum
  linarith

end Zeta23.Step4Compression.Weighted.S1
