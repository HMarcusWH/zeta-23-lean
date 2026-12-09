import Zeta23.Step4Compression.Weighted.S2.EndpointResidueControl
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorResidueCancellation

/-!
A conditional endpoint improvement for the actual centered prime error.
Cancellation on and to the right of a line leaves a strict-left summable
series, so the error is little-o at that line without a uniform exponent gap.

`SevenEighthsNonvanishing` excludes only Re(s) > 7/8. The equality-line
cancellation premise below is additional arithmetic, not supplied by that
interface. No selected-prime supplier or terminal is asserted here.

The arithmetic formula, occurrences, signs and polar normalization retain the
attributed Alpöge / Claude / Anthropic source and the project's port provenance
from lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207 (Apache-2.0).
The regrouping proof follows the existing strict-right subseries argument.
-/

noncomputable section
open Real Complex DirichletCharacter Filter Set
open scoped Topology
open Zeta23.RHReference Zeta23.Step4Compression.Analytic.Perron
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Zeta23.Step4Compression.Weighted.S2

private def endpointCoefficient (d : Nat.Primes) (j : PrimeErrorZeroOccurrence d) : ℂ :=
  primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j - 1))

private theorem summable_endpoint_occurrence_powers (d : Nat.Primes)
    {x : ℝ} (hx : 1 ≤ x) :
    Summable fun j => endpointCoefficient d j * (x : ℂ) ^ (primeErrorZero d j - 1) := by
  apply (summable_primeError_zero_residue_norm d).of_norm_bounded
  intro j
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Real.rpow_le_one_of_one_le_of_nonpos hx
  rw [Complex.sub_re, Complex.one_re]
  exact sub_nonpos.mpr j.1.2.2.le

private theorem closed_right_residue_subseries_eq_zero (d : Nat.Primes)
    {x θ : ℝ} (hx : 1 ≤ x)
    (cancel : ∀ ρ : ℂ, θ ≤ ρ.re → weightedResidue d ρ = 0) :
    (∑' j : {j : PrimeErrorZeroOccurrence d // θ ≤ (primeErrorZero d j).re},
      endpointCoefficient d j * (x : ℂ) ^ (primeErrorZero d j - 1)) = 0 := by
  classical
  let S := {j : PrimeErrorZeroOccurrence d | θ ≤ (primeErrorZero d j).re}
  let f := fun j => endpointCoefficient d j * (x : ℂ) ^ (primeErrorZero d j - 1)
  have hf : Summable f := summable_endpoint_occurrence_powers d hx
  change (∑' j : S, f j) = 0
  rw [tsum_subtype S f, (hf.indicator S).tsum_sigma]
  trans ∑' _p : {z : ℂ // 0 < z.re ∧ z.re < 1}, (0 : ℂ)
  · apply tsum_congr
    intro p
    rw [tsum_fintype, Fintype.sum_sigma]
    by_cases hp : θ ≤ p.1.re
    · have hs : ∀ χ k, ⟨p, χ, k⟩ ∈ S := fun _ _ => hp
      simp only [Set.indicator_of_mem (hs _ _)]
      change (∑ χ : DirichletCharacter ℂ 18480,
        ∑ k : PrimeErrorMultiplicity d p.1 χ,
          primeErrorOccurrenceWeight k / (p.1 * (p.1 - 1)) *
            (x : ℂ) ^ (p.1 - 1)) = 0
      simp_rw [← Finset.sum_mul]
      rw [primeError_occurrences_at, cancel _ hp, zero_mul]
    · have hn : ∀ χ k, ⟨p, χ, k⟩ ∉ S := fun _ _ => hp
      simp only [Set.indicator_of_notMem (hn _ _), Finset.sum_const_zero]
  · simp

/-- Closed-half-plane cancellation yields every positive amplitude at the
boundary exponent. The fixed prime is chosen before the eventual cutoff. -/
theorem primeError_little_o_of_closed_residue_cancellation
    (hNV : SevenEighthsNonvanishing) (d : Nat.Primes) (hd : AllowedPrime d)
    {θ : ℝ} (hθ : (1 : ℝ) / 16 < θ)
    (cancel : ∀ ρ : ℂ, θ ≤ ρ.re → weightedResidue d ρ = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      |primeError (d : ℕ) 18480 x| ≤ ε * x ^ (θ - 1) := by
  classical
  let G := {j : PrimeErrorZeroOccurrence d | (primeErrorZero d j).re < θ}
  obtain ⟨hd7, hcop⟩ := allowed_prime_facts hd
  obtain ⟨B, hB, line⟩ := primeErrorPerron_sixteenth_line hNV (d : ℕ) 18480 hd7 hcop
  let C := ‖1 / (2 * (Real.pi : ℂ))‖ * B
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hB
  have hsmall := eventual_residue_bound_of_strict_locations
    (fun j : G => primeErrorZero d j) (fun j : G => endpointCoefficient d j)
    hθ hC hε (fun j => j.2) ((summable_primeError_zero_residue_norm d).subtype G)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  let V := VerticalIntegral' (primeErrorPerronIntegrand (d : ℕ) 18480 x) (1 / 16)
  have bound : ‖V‖ ≤ C * x ^ ((1 : ℝ) / 16 - 1) := by
    dsimp only [V]
    rw [verticalIntegral'_eq_height_integral, norm_mul,
      show (1 : ℝ) / 16 - 1 = -(15 / 16) by norm_num]
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left
      (line x (zero_lt_one.trans_le hx1)).2 (norm_nonneg (1 / (2 * (Real.pi : ℂ))))
  let f := fun j => endpointCoefficient d j * (x : ℂ) ^ (primeErrorZero d j - 1)
  have hf : Summable f := summable_endpoint_occurrence_powers d hx1
  have hbad : (∑' j : ↑Gᶜ, f j) = 0 := by
    have hc : Gᶜ = {j : PrimeErrorZeroOccurrence d | θ ≤ (primeErrorZero d j).re} := by
      apply Set.ext
      intro j
      change (¬ (primeErrorZero d j).re < θ) ↔ θ ≤ (primeErrorZero d j).re
      exact not_lt
    rw [hc]
    exact closed_right_residue_subseries_eq_zero d hx1 cancel
  have split := hf.tsum_subtype_add_tsum_subtype_compl G
  rw [hbad, add_zero] at split
  have hformula := primeError_centered_character_formula hNV d hd hx1
  change (primeError (d : ℕ) 18480 x : ℂ) = V + ∑' j, f j at hformula
  rw [← split] at hformula
  calc
    |primeError (d : ℕ) 18480 x| = ‖(primeError (d : ℕ) 18480 x : ℂ)‖ := by simp
    _ = ‖V + ∑' j : G, f j‖ := congrArg norm hformula
    _ ≤ ‖V‖ + ‖∑' j : G, f j‖ := norm_add_le _ _
    _ ≤ C * x ^ ((1 : ℝ) / 16 - 1) + ‖∑' j : G, f j‖ := add_le_add_right bound _
    _ ≤ _ := hx

private theorem endpoint_weightedResidue_zero_above_eighth
    (hNV : SevenEighthsNonvanishing) (d : Nat.Primes) {ρ : ℂ}
    (hρ : (7 : ℝ) / 8 < ρ.re) : weightedResidue d ρ = 0 := by
  by_cases h1 : ρ.re < 1
  · rw [← primeError_occurrences_at]
    apply Finset.sum_eq_zero
    intro χ _
    apply Finset.sum_eq_zero
    intro k _
    let j : PrimeErrorZeroOccurrence d := ⟨⟨ρ, by linarith, h1⟩, χ, k⟩
    exact ((not_lt_of_ge (primeError_zero_strip_of_seven_eighths hNV d j).2) hρ).elim
  · exact weightedResidue_eq_zero_of_one_le_re d (le_of_not_gt h1)

/-- At the seven-eighths endpoint only the equality-line cancellation is an
extra premise; the explicit nonvanishing interface supplies the open right side. -/
theorem primeError_eighth_little_o_of_boundary_cancellation
    (hNV : SevenEighthsNonvanishing) (d : Nat.Primes) (hd : AllowedPrime d)
    (cancel : ∀ ρ : ℂ, ρ.re = (7 : ℝ) / 8 → weightedResidue d ρ = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      |primeError (d : ℕ) 18480 x| ≤ ε * x ^ (-(1 : ℝ) / 8) := by
  have hclosed (ρ : ℂ) (hρ : (7 : ℝ) / 8 ≤ ρ.re) : weightedResidue d ρ = 0 := by
    rcases eq_or_lt_of_le hρ with he | hl
    · exact cancel ρ he.symm
    · exact endpoint_weightedResidue_zero_above_eighth hNV d hl
  simpa only [show (7 : ℝ) / 8 - 1 = -(1 : ℝ) / 8 by norm_num] using
    primeError_little_o_of_closed_residue_cancellation hNV d hd
      (θ := (7 : ℝ) / 8) (by norm_num) hclosed ε hε

/-- The amplitude-one endpoint follows from actual equality-line cancellation,
not from a constant-times bound at the same exponent. -/
theorem primeError_eighth_coefficient_one_of_boundary_cancellation
    (hNV : SevenEighthsNonvanishing) (d : Nat.Primes) (hd : AllowedPrime d)
    (cancel : ∀ ρ : ℂ, ρ.re = (7 : ℝ) / 8 → weightedResidue d ρ = 0) :
    ∀ᶠ x : ℝ in atTop,
      primeError (d : ℕ) 18480 x ≤ x ^ (-(1 : ℝ) / 8) := by
  filter_upwards [primeError_eighth_little_o_of_boundary_cancellation hNV d hd cancel
    1 zero_lt_one] with x hx
  exact (le_abs_self _).trans (by simpa only [one_mul] using hx)

end Zeta23.Step4Compression.Weighted.S2
