import Zeta23Arithmetic.Research.Step4Compression.Continuation.BoundaryPrimePopulation
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimitiveCharacterOrders

/-! Character zeros of the actual centered prime error, with one index for
each unit of analytic order. The denominator convention here is ρ(ρ−1).
The polar residue in the source uses ρ(1−ρ). -/

noncomputable section
open Real Filter
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Analytic.Perron
open Zeta23.Step4Compression.Common

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- At each zero location and character, a repeated zero contributes once
per unit of its order. Common zeros remain as separate signed occurrences. -/
abbrev PrimeErrorMultiplicity (d : Nat.Primes) (z : ℂ) (χ : DirichletCharacter ℂ 18480) :=
  Fin (analyticOrderNatAt (entireL χ) z) ⊕
  Fin (analyticOrderNatAt (entireL (quadTwist χ (d : ℕ))) z)

/-- The coefficient of an untwisted zero is negative for the denominator
ρ(ρ−1). A twisted zero has the opposite sign. -/
def primeErrorOccurrenceWeight {d : Nat.Primes} {z : ℂ} {χ : DirichletCharacter ℂ 18480}
    (j : PrimeErrorMultiplicity d z χ) : ℂ :=
  Sum.elim (fun _ => -(Nat.totient 18480 : ℂ)⁻¹) (fun _ => (Nat.totient 18480 : ℂ)⁻¹) j

theorem norm_primeErrorOccurrenceWeight {d : Nat.Primes} {z : ℂ} {χ : DirichletCharacter ℂ 18480}
    (j : PrimeErrorMultiplicity d z χ) :
    ‖primeErrorOccurrenceWeight j‖ = (Nat.totient 18480 : ℝ)⁻¹ := by
  cases j with
  | inl j =>
    change ‖-(Nat.totient 18480 : ℂ)⁻¹‖ = _
    rw [norm_neg, norm_inv, Complex.norm_natCast]
  | inr j =>
    change ‖(Nat.totient 18480 : ℂ)⁻¹‖ = _
    rw [norm_inv, Complex.norm_natCast]

/-- Summing the occurrences at a fixed location reproduces the polar
coefficient used by the source, also when the orders cancel. -/
theorem primeError_occurrences_at (d : Nat.Primes) (z : ℂ) :
    (∑ χ : DirichletCharacter ℂ 18480, ∑ j : PrimeErrorMultiplicity d z χ,
        primeErrorOccurrenceWeight j / (z * (z-1))) = weightedResidue d z := by
  classical
  unfold weightedResidue
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Fintype.sum_sum_type]
  change (∑ _j : Fin (analyticOrderNatAt (entireL χ) z), -(Nat.totient 18480 : ℂ)⁻¹ / (z*(z-1))) +
      (∑ _j : Fin (analyticOrderNatAt (entireL (quadTwist χ (d : ℕ))) z),
        (Nat.totient 18480 : ℂ)⁻¹ / (z*(z-1))) = _
  simp only [Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show z*(1-z) = -(z*(z-1)) by ring]
  simp only [div_eq_mul_inv, inv_neg]
  ring

/-- Global occurrences in the open critical strip. -/
abbrev PrimeErrorZeroOccurrence (d : Nat.Primes) :=
  (z : {z : ℂ // 0 < z.re ∧ z.re < 1}) ×
  (χ : DirichletCharacter ℂ 18480) × PrimeErrorMultiplicity d z.1 χ

def primeErrorZero (d : Nat.Primes) (j : PrimeErrorZeroOccurrence d) : ℂ := j.1.1

def primeErrorZeroWeight (d : Nat.Primes) (j : PrimeErrorZeroOccurrence d) : ℂ :=
  primeErrorOccurrenceWeight j.2.2

/-- Translate the all-character nonvanishing interface to the strip used
by the actual counted formula, retaining each occurrence before cancellation. -/
theorem primeError_zero_strip_of_seven_eighths (hNV : SevenEighthsNonvanishing)
    (d : Nat.Primes) (j : PrimeErrorZeroOccurrence d) :
    1/8 ≤ (primeErrorZero d j).re ∧ (primeErrorZero d j).re ≤ 7/8 := by
  cases h : j.2.2 with
  | inl k => exact primeError_character_order_strip hNV _ j.1.2.1 j.1.2.2 k
  | inr k => exact primeError_character_order_strip hNV _ j.1.2.1 j.1.2.2 k

/-- A compact disk contains finitely many distinct zeros of each entire
character function. Nonvanishing at 1 rules out the identically zero case. -/
theorem finite_entireL_zero_sites {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (R : ℝ) : (Metric.closedBall (0 : ℂ) R ∩ {z | entireL χ z = 0}).Finite := by
  have ha : AnalyticOnNhd ℂ (entireL χ) Set.univ := fun z _ => analyticAt_entireL χ z
  have h := ha.preimage_zero_mem_codiscrete (entireL_ne_zero χ (s := (1 : ℂ)) (by simp))
  have hs := (isCompact_closedBall (0 : ℂ) R).finite_sdiff_of_mem_codiscreteWithin
    ((codiscreteWithin_le_codiscrete_inf_principal _).trans inf_le_left h)
  apply hs.subset
  intro z hz
  exact ⟨hz.1, by simpa using hz.2⟩

/-- Count each occurrence separately, including repeated zeros and common
zeros of different characters. Finiteness of a height band follows from
compactness; the quantitative logarithmic bound is a distinct input. -/
theorem finite_primeError_occurrence_band (d : Nat.Primes) (n : ℕ) :
    Finite {j : PrimeErrorZeroOccurrence d // zeroHeightBand (primeErrorZero d j) = n} := by
  classical
  let B := Metric.closedBall (0 : ℂ) ((n : ℝ) + 2)
  let Z : Set ℂ := ⋃ χ : DirichletCharacter ℂ 18480,
    (B ∩ {z | entireL χ z = 0}) ∪ (B ∩ {z | entireL (quadTwist χ (d : ℕ)) z = 0})
  have hZ : Z.Finite := Set.finite_iUnion fun χ =>
    (finite_entireL_zero_sites χ _).union (finite_entireL_zero_sites (quadTwist χ (d : ℕ)) _)
  let : Finite Z := hZ
  let Points := {z : {z : ℂ // 0 < z.re ∧ z.re < 1} // z.1 ∈ Z}
  let toSite : Points → Z := fun z => ⟨z.1.1,z.2⟩
  let : Finite Points := Finite.of_injective toSite fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : Z => (z : ℂ)) h))
  let Codes := (z : Points) × (χ : DirichletCharacter ℂ 18480) × PrimeErrorMultiplicity d z.1.1 χ
  have small {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ)
      (k : Fin (analyticOrderNatAt (entireL χ) z)) : entireL χ z = 0 := by
    by_contra hn
    have hz : analyticOrderNatAt (entireL χ) z = 0 := by
      simp [analyticOrderNatAt, (analyticAt_entireL χ z).analyticOrderAt_eq_zero.mpr hn]
    exact (Nat.not_lt_zero k.1) (hz ▸ k.isLt)
  have site (j : PrimeErrorZeroOccurrence d) (hj : zeroHeightBand (primeErrorZero d j) = n) :
      j.1.1 ∈ Z := by
    have hf := Nat.lt_floor_add_one |j.1.1.im|
    change ⌊|j.1.1.im|⌋₊ = n at hj
    rw [hj] at hf
    have hb : j.1.1 ∈ B := by
      change dist j.1.1 0 ≤ _
      rw [dist_zero_right]
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [abs_of_pos j.1.2.1]
      linarith [j.1.2.2]
    refine Set.mem_iUnion.mpr ⟨j.2.1, ?_⟩
    cases h : j.2.2 with
    | inl k => exact Or.inl ⟨hb,small _ _ k⟩
    | inr k => exact Or.inr ⟨hb,small _ _ k⟩
  let enc : {j : PrimeErrorZeroOccurrence d // zeroHeightBand (primeErrorZero d j) = n} → Codes :=
    fun j => ⟨⟨j.1.1,site j.1 j.2⟩,j.1.2⟩
  let dec : Codes → PrimeErrorZeroOccurrence d := fun j => ⟨j.1.1,j.2⟩
  exact Finite.of_injective enc fun a b h => Subtype.ext (congrArg dec h)

/-- The arithmetic height cutoff supplies the enumeration used by the
unit-band counting estimate. -/
noncomputable instance primeErrorBandFintype (d : Nat.Primes) (n : ℕ) :
    Fintype {j : PrimeErrorZeroOccurrence d // zeroHeightBand (primeErrorZero d j) = n} :=
  @Fintype.ofFinite _ (finite_primeError_occurrence_band d n)

/-- A counted formula for these actual occurrences no longer has arbitrary
residue coefficients or a coefficient-bound assumption. -/
theorem primeError_eighth_of_character_zeros (d : Nat.Primes)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hstrip : ∀ j, 1/8 ≤ (primeErrorZero d j).re ∧ (primeErrorZero d j).re ≤ 7/8)
    (hcount : ∀ n : ℕ, (Fintype.card {j : PrimeErrorZeroOccurrence d //
      zeroHeightBand (primeErrorZero d j) = n} : ℝ) ≤ K * Real.log ((n : ℝ)+2))
    (V : ℝ → ℂ) (hline : ∀ᶠ x : ℝ in atTop, ‖V x‖ ≤ C * x ^ ((1 : ℝ)/16 - 1))
    (hformula : ∀ᶠ x : ℝ in atTop, (primeError (d : ℕ) 18480 x : ℂ) = V x +
      ∑' j, primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j - 1)) *
        (x : ℂ) ^ (primeErrorZero d j - 1)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, |primeError (d : ℕ) 18480 x| ≤ L * x ^ (-(1:ℝ)/8) :=
  primeError_eighth_of_counted_formula (d : ℕ) 18480 (primeErrorZero d) (primeErrorZeroWeight d)
    V (B := (Nat.totient 18480 : ℝ)⁻¹) (by positivity) hK hC hstrip
    (fun j => (norm_primeErrorOccurrenceWeight j.2.2).le) hcount hline hformula

/-- On the critical line the same centered formula gives every positive
tolerance at a fixed prime. The start may depend on the prime and tolerance. -/
theorem primeError_all_tolerances_of_character_formula (d : Nat.Primes)
    (hzeros : ∀ j, (primeErrorZero d j).re ≤ 1/2)
    (hsum : Summable fun j => ‖primeErrorZeroWeight d j /
      (primeErrorZero d j * (primeErrorZero d j - 1))‖)
    {C : ℝ} (hC : 0 ≤ C) (V : ℝ → ℂ)
    (hline : ∀ᶠ x : ℝ in atTop, ‖V x‖ ≤ C * x ^ ((1 : ℝ)/16 - 1))
    (hformula : ∀ᶠ x : ℝ in atTop, (primeError (d : ℕ) 18480 x : ℂ) = V x +
      ∑' j, primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j - 1)) *
        (x : ℂ) ^ (primeErrorZero d j - 1)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, |primeError (d : ℕ) 18480 x| ≤ x ^ (-(1:ℝ)/2 + η) := by
  let a := fun j => primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j - 1))
  obtain ⟨B,hB⟩ := eventual_strict_power_gap (-(1:ℝ)/2 + η) ((1:ℝ)/2 - 1)
    (C + ∑' j, ‖a j‖) (by linarith)
  filter_upwards [hline,hformula,eventually_ge_atTop B,eventually_ge_atTop (1:ℝ)] with x hv he hx hx1
  have ht := boundary_bound_of_residues (primeErrorZero d) a hx1 (by norm_num : (1:ℝ)/16 ≤ 1/2)
    hC hzeros hsum he hv
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  exact ht.trans (hB x hx).le

end Zeta23Arithmetic.Research.Step4Compression.Continuation
