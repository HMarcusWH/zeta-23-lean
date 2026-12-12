import Zeta23.Step4Compression.Common.FiniteWeightPersistence
import Zeta23.Step4Compression.Weighted.S1.BadDensity
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26Population

/-!
# Finite energy snapshots and fixed-prime exceptions

The missing analytic estimate remains an explicit uniform bound on the
log-weighted mass of finite bad-energy snapshots.  Under that hypothesis,
the finite-weight persistence lemma gives summable fixed-prime exceptions.
The selected prime and its cofinal constant are fixed before the horizon.
No independent arithmetic upper or RH conclusion is asserted here.
-/

noncomputable section
open Filter Set Finset
open scoped BigOperators Topology
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Zeta23.Step4Compression.Weighted.S1

/-- Genuine prime labels at or below a natural cutoff. -/
def finitePrimeLabels (X : ℕ) : Finset Nat.Primes := by
  classical
  exact (Finset.range (X + 1)).preimage Subtype.val (by
    intro a _ b _ hab
    exact Subtype.val_injective hab)

@[simp] theorem mem_finitePrimeLabels (d : Nat.Primes) (X : ℕ) :
    d ∈ finitePrimeLabels X ↔ (d : ℕ) ≤ X := by
  classical
  unfold finitePrimeLabels
  exact (Finset.mem_preimage (s := Finset.range (X + 1))
    (f := fun p : Nat.Primes => p.val) (x := d)
    (hf := Subtype.val_injective.injOn)).trans (Finset.mem_range.trans Nat.lt_succ_iff)

/-- The energy and cutoff in a snapshot are shared by all prime labels.
The positive amplitude A d is fixed per prime before the snapshot index.
The energy is the actual positive-part complete-window energy. -/
def energyBadSnapshot (κ : ℝ) (A : Nat.Primes → ℝ) (X : ℕ) (Y : ℝ) :
    Finset Nat.Primes := by
  classical
  exact (finitePrimeLabels X).filter
    (fun d => AllowedPrime d ∧ A d * Y ^ κ < weightedEnergy d Y)

@[simp] theorem mem_energyBadSnapshot (d : Nat.Primes) (κ : ℝ)
    (A : Nat.Primes → ℝ) (X : ℕ) (Y : ℝ) :
    d ∈ energyBadSnapshot κ A X Y ↔
      (d : ℕ) ≤ X ∧ AllowedPrime d ∧ A d * Y ^ κ < weightedEnergy d Y := by
  classical
  simp [energyBadSnapshot]

/-- Negating the exact cofinal Good predicate gives eventual strict failure
for each chosen positive constant.  The prime stays fixed throughout. -/
theorem eventually_energy_gt_of_not_good (κ : ℝ) (d : Nat.Primes)
    (hd : AllowedPrime d) (hnot : ¬ Good κ d) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ Y : ℝ in atTop, C * Y ^ κ < weightedEnergy d Y := by
  classical
  have hfail : ¬ ∀ B : ℝ, ∃ Y : ℝ,
      max B 2 ≤ Y ∧ weightedEnergy d Y ≤ C * Y ^ κ := by
    intro h
    exact hnot ⟨hd, C, hC, h⟩
  push_neg at hfail
  obtain ⟨B, hB⟩ := hfail
  exact (eventually_ge_atTop (max B 2)).mono (fun Y hY => hB Y hY)

/-- A uniform finite-horizon bad-mass bound pays for summability of the
fixed-prime exceptions.  Both cutoff sequences must tend to infinity.
The bound K is uniform in the snapshot index n. -/
theorem summable_not_good_of_bounded_energy_snapshots
    (κ : ℝ) (A : Nat.Primes → ℝ) (hA : ∀ d, AllowedPrime d → 0 < A d)
    (X : ℕ → ℕ) (Y : ℕ → ℝ)
    (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop)
    (K : ℝ)
    (hbound : ∀ n, ∑ d ∈ energyBadSnapshot κ A (X n) (Y n),
      Real.log (d.1 : ℝ) / d.1 ≤ K) :
    Summable (MassWeight {d | AllowedPrime d ∧ ¬ Good κ d}) := by
  classical
  let w : Nat.Primes → ℝ := fun d => Real.log (d.1 : ℝ) / d.1
  have hw (d : Nat.Primes) : 0 ≤ w d := by
    have hd1 : (1 : ℝ) ≤ d.1 := by exact_mod_cast d.property.one_lt.le
    exact div_nonneg (Real.log_nonneg hd1) (Nat.cast_nonneg _)
  have hpersist (d : Nat.Primes) (hd : AllowedPrime d ∧ ¬ Good κ d) :
      ∀ᶠ n : ℕ in atTop, d ∈ energyBadSnapshot κ A (X n) (Y n) := by
    have hx : ∀ᶠ n : ℕ in atTop, d.1 ≤ X n :=
      hX.eventually (eventually_ge_atTop d.1)
    have hy := hY.eventually
      (eventually_energy_gt_of_not_good κ d hd.1 hd.2 (A d) (hA d hd.1))
    filter_upwards [hx, hy] with n hxn hyn
    exact (mem_energyBadSnapshot d κ A (X n) (Y n)).mpr ⟨hxn, hd.1, hyn⟩
  have hs := summable_indicator_of_bounded_persistent_snapshots w hw
    {d | AllowedPrime d ∧ ¬ Good κ d}
    (fun n => energyBadSnapshot κ A (X n) (Y n)) K hbound hpersist
  refine hs.congr ?_
  intro d
  by_cases hd : d ∈ {p : Nat.Primes | AllowedPrime p ∧ ¬ Good κ p}
  · simp only [Set.indicator_of_mem hd, MassWeight, if_pos hd, w]
  · simp only [Set.indicator_of_notMem hd, MassWeight, if_neg hd]

/-- The actual allowed prime class has divergent log-weighted mass.  A
summable exceptional subset therefore leaves divergent mass of good primes. -/
theorem massInf_good_of_summable_not_good (κ : ℝ)
    (hbad : Summable (MassWeight {d | AllowedPrime d ∧ ¬ Good κ d})) :
    MassInf {d | Good κ d} := by
  classical
  intro hgood
  apply m26_allowed_massInf
  refine (hgood.add hbad).congr ?_
  intro d
  by_cases hg : Good κ d
  · simp [MassWeight, hg, hg.1]
  · by_cases hd : AllowedPrime d <;> simp [MassWeight, hg, hd]

/-- Conditional population extraction at one energy exponent, without any
moving-prime witness or uniform prime-dependent energy threshold. -/
theorem countRich_good_of_bounded_energy_snapshots
    (κ : ℝ) (A : Nat.Primes → ℝ) (hA : ∀ d, AllowedPrime d → 0 < A d)
    (X : ℕ → ℕ) (Y : ℕ → ℝ)
    (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop)
    (K : ℝ)
    (hbound : ∀ n, ∑ d ∈ energyBadSnapshot κ A (X n) (Y n),
      Real.log (d.1 : ℝ) / d.1 ≤ K) :
    CountRich {d | Good κ d} := by
  exact massInf_implies_countRich _ (massInf_good_of_summable_not_good κ
    (summable_not_good_of_bounded_energy_snapshots κ A hA X Y hX hY K hbound))

/-- The same finite-snapshot hypothesis selects a genuinely good fixed prime
at the requested finite twist rectangle.  The arithmetic snapshot estimate
remains an explicit premise. -/
theorem selected_good_of_bounded_energy_snapshots
    (κ : ℝ) (A : Nat.Primes → ℝ) (hA : ∀ d, AllowedPrime d → 0 < A d)
    (X : ℕ → ℕ) (Y : ℕ → ℝ)
    (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop)
    (K : ℝ)
    (hbound : ∀ n, ∑ d ∈ energyBadSnapshot κ A (X n) (Y n),
      Real.log (d.1 : ℝ) / d.1 ≤ K)
    (b T : ℝ) (hb : 1 / 2 < b) (hT : 0 ≤ T) :
    ∃ d : Nat.Primes, AllowedPrime d ∧ TwistsAvoid d b T ∧ Good κ d := by
  obtain ⟨d, hg, havoid⟩ := countRich_twist_selection {d | Good κ d} b T
    (fun d hd => hd.1)
    (countRich_good_of_bounded_energy_snapshots κ A hA X Y hX hY K hbound)
    hb hT
  exact ⟨d, hg.1, havoid, hg⟩

end Zeta23.Step4Compression.Weighted.S1
