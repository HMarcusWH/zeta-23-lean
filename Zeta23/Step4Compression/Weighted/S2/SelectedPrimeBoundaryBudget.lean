import Zeta23.Step4Compression.Weighted.S2.EndpointResidueControl
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorClosedEndpoint
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
The seven-eighths coefficient-one receiver only needs a strict budget on the
TOTAL NORM OF THE SIGNED SITE RESIDUES on the boundary. Coincident untwisted
and twisted occurrences are grouped before taking norms. This budget is weaker
than cancellation of every boundary residue; no actual prime meeting it is
supplied. `SevenEighthsNonvanishing` remains an explicit premise.

This is an actual arithmetic receiving theorem, not an independent S2.04
supplier. The centered formula and the signed multiplicity conventions retain
Alpöge / Claude / Anthropic attribution and the port provenance
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207 (Apache-2.0).
-/

noncomputable section
open Real Complex DirichletCharacter Filter Set
open scoped Topology
open Zeta23.RHReference Zeta23.Step4Compression.Analytic.Perron
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Zeta23.Step4Compression.Weighted.S2

private abbrev BoundaryBudgetStrip := {z : ℂ // 0 < z.re ∧ z.re < 1}

private def boundaryBudgetCoefficient (d : Nat.Primes)
    (j : PrimeErrorZeroOccurrence d) : ℂ :=
  primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j - 1))

/-- The nonnegative occurrence mass controls the norms AFTER exact signed
coincident-site grouping. Summability is derived, not an added premise. -/
private theorem summable_grouped_residue_norm (d : Nat.Primes) :
    Summable fun ρ : BoundaryBudgetStrip => ‖weightedResidue d ρ.1‖ := by
  classical
  let a := boundaryBudgetCoefficient d
  have ha : Summable fun j : PrimeErrorZeroOccurrence d => ‖a j‖ :=
    summable_primeError_zero_residue_norm d
  have hm := ((summable_sigma_of_nonneg
    (fun j : PrimeErrorZeroOccurrence d => norm_nonneg (a j))).mp ha).2
  apply hm.of_norm_bounded
  intro ρ
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), tsum_fintype]
  have heq :
      (∑ q : (χ : DirichletCharacter ℂ 18480) × PrimeErrorMultiplicity d ρ.1 χ,
        a ⟨ρ, q⟩) = weightedResidue d ρ.1 := by
    rw [Fintype.sum_sigma]
    exact primeError_occurrences_at d ρ.1
  rw [← heq]
  exact norm_sum_le _ _

private theorem summable_boundaryBudget_powers (d : Nat.Primes)
    {x : ℝ} (hx : 1 ≤ x) :
    Summable fun j => boundaryBudgetCoefficient d j *
      (x : ℂ) ^ (primeErrorZero d j - 1) := by
  apply (summable_primeError_zero_residue_norm d).of_norm_bounded
  intro j
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Real.rpow_le_one_of_one_le_of_nonpos hx
  rw [Complex.sub_re, Complex.one_re]
  exact sub_nonpos.mpr j.1.2.2.le

/-- Regroup the actual complete signed series by its exact complex location. -/
private theorem boundaryBudget_group_occurrences (d : Nat.Primes)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑' j, boundaryBudgetCoefficient d j * (x : ℂ) ^ (primeErrorZero d j - 1)) =
      ∑' ρ : BoundaryBudgetStrip, weightedResidue d ρ.1 * (x : ℂ) ^ (ρ.1 - 1) := by
  classical
  rw [(summable_boundaryBudget_powers d hx).tsum_sigma]
  apply tsum_congr
  intro ρ
  rw [tsum_fintype, Fintype.sum_sigma]
  change (∑ χ : DirichletCharacter ℂ 18480,
    ∑ k : PrimeErrorMultiplicity d ρ.1 χ,
      primeErrorOccurrenceWeight k / (ρ.1 * (ρ.1 - 1)) * (x : ℂ) ^ (ρ.1 - 1)) = _
  simp_rw [← Finset.sum_mul]
  rw [primeError_occurrences_at]

private theorem boundaryBudget_residue_zero_above_eighth
    (hNV : SevenEighthsNonvanishing) (d : Nat.Primes) (ρ : BoundaryBudgetStrip)
    (hρ : (7 : ℝ) / 8 < ρ.1.re) : weightedResidue d ρ.1 = 0 := by
  classical
  rw [← primeError_occurrences_at]
  apply Finset.sum_eq_zero
  intro χ _
  apply Finset.sum_eq_zero
  intro k _
  let j : PrimeErrorZeroOccurrence d := ⟨ρ, χ, k⟩
  exact ((not_lt_of_ge (primeError_zero_strip_of_seven_eighths hNV d j).2) hρ).elim

/-- A strict signed boundary-mass budget supplies coefficient one at the
seven-eighths exponent. The same actual prime is fixed before the cutoff.
This does not prove that the boundary budget or the prime selection holds. -/
theorem primeError_eighth_coefficient_one_of_signed_boundary_budget
    (hNV : SevenEighthsNonvanishing) (d : Nat.Primes) (hd : AllowedPrime d)
    (hbudget : (∑' ρ : {z : ℂ // 0 < z.re ∧ z.re < 1},
      if ρ.1.re = (7 : ℝ) / 8 then ‖weightedResidue d ρ.1‖ else 0) < 1) :
    ∀ᶠ x : ℝ in atTop,
      primeError (d : ℕ) 18480 x ≤ x ^ (-(1 : ℝ) / 8) := by
  classical
  let G := {ρ : BoundaryBudgetStrip | ρ.1.re < (7 : ℝ) / 8}
  let m := fun ρ : BoundaryBudgetStrip =>
    if ρ.1.re = (7 : ℝ) / 8 then ‖weightedResidue d ρ.1‖ else 0
  let A := ∑' ρ : BoundaryBudgetStrip, m ρ
  have hA : A < 1 := hbudget
  have hnorm := summable_grouped_residue_norm d
  have hm : Summable m := by
    simpa only [Set.indicator_apply] using
      hnorm.indicator {ρ : BoundaryBudgetStrip | ρ.1.re = (7 : ℝ) / 8}
  obtain ⟨hd7, hcop⟩ := allowed_prime_facts hd
  obtain ⟨B, hB, line⟩ := primeErrorPerron_sixteenth_line hNV (d : ℕ) 18480 hd7 hcop
  let C := ‖1 / (2 * (Real.pi : ℂ))‖ * B
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hB
  have hsmall := eventual_residue_bound_of_strict_locations
    (fun ρ : G => ρ.1.1) (fun ρ : G => weightedResidue d ρ.1.1)
    (θ := (7 : ℝ) / 8) (C := C) (ε := 1 - A)
    (by norm_num) hC (sub_pos.mpr hA) (fun ρ => ρ.2) (hnorm.subtype G)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  let V := VerticalIntegral' (primeErrorPerronIntegrand (d : ℕ) 18480 x) (1 / 16)
  let f := fun ρ : BoundaryBudgetStrip => weightedResidue d ρ.1 * (x : ℂ) ^ (ρ.1 - 1)
  let g := fun ρ : BoundaryBudgetStrip => if ρ.1.re = (7 : ℝ) / 8 then f ρ else 0
  have hV : ‖V‖ ≤ C * x ^ ((1 : ℝ) / 16 - 1) := by
    dsimp only [V]
    rw [verticalIntegral'_eq_height_integral, norm_mul,
      show (1 : ℝ) / 16 - 1 = -(15 / 16) by norm_num]
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left
      (line x hx0).2 (norm_nonneg (1 / (2 * (Real.pi : ℂ))))
  have hf : Summable f := by
    apply hnorm.of_norm_bounded
    intro ρ
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply Real.rpow_le_one_of_one_le_of_nonpos hx1
    rw [Complex.sub_re, Complex.one_re]
    exact sub_nonpos.mpr ρ.2.2.le
  have hgnorm (ρ : BoundaryBudgetStrip) :
      ‖g ρ‖ = m ρ * x ^ ((7 : ℝ) / 8 - 1) := by
    by_cases hρ : ρ.1.re = (7 : ℝ) / 8
    · simp only [g, m, if_pos hρ, f, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re, hρ]
    · simp only [g, m, if_neg hρ, norm_zero, zero_mul]
  have hgsum : Summable fun ρ : BoundaryBudgetStrip => ‖g ρ‖ := by
    simp_rw [hgnorm]
    exact hm.mul_right _
  have hg : ‖∑' ρ : BoundaryBudgetStrip, g ρ‖ ≤ A * x ^ ((7 : ℝ) / 8 - 1) := by
    calc
      _ ≤ ∑' ρ : BoundaryBudgetStrip, ‖g ρ‖ := norm_tsum_le_tsum_norm hgsum
      _ = _ := by simp_rw [hgnorm]; rw [tsum_mul_right]
  have hcomp : (∑' ρ : ↑Gᶜ, f ρ) = ∑' ρ : BoundaryBudgetStrip, g ρ := by
    rw [tsum_subtype Gᶜ f]
    apply tsum_congr
    intro ρ
    by_cases hlt : ρ.1.re < (7 : ℝ) / 8
    · have hne : ρ.1.re ≠ (7 : ℝ) / 8 := ne_of_lt hlt
      rw [Set.indicator_of_notMem (show ρ ∉ Gᶜ from fun h => h hlt)]
      simp only [g, if_neg hne]
    · rw [Set.indicator_of_mem (show ρ ∈ Gᶜ from hlt)]
      by_cases he : ρ.1.re = (7 : ℝ) / 8
      · simp only [g, if_pos he]
      · have hz := boundaryBudget_residue_zero_above_eighth hNV d ρ (by linarith)
        simp only [g, if_neg he, f, hz, zero_mul]
  have split := hf.tsum_subtype_add_tsum_subtype_compl G
  rw [hcomp] at split
  have hformula := primeError_centered_character_formula hNV d hd hx1
  rw [boundaryBudget_group_occurrences d hx1] at hformula
  change (primeError (d : ℕ) 18480 x : ℂ) = V + ∑' ρ : BoundaryBudgetStrip, f ρ at hformula
  rw [← split] at hformula
  have htotal : |primeError (d : ℕ) 18480 x| ≤ x ^ ((7 : ℝ) / 8 - 1) := by
    calc
      |primeError (d : ℕ) 18480 x| = ‖(primeError (d : ℕ) 18480 x : ℂ)‖ := by simp
      _ = ‖(V + ∑' ρ : G, f ρ) + ∑' ρ : BoundaryBudgetStrip, g ρ‖ := by
        rw [hformula, add_assoc]
      _ ≤ (‖V‖ + ‖∑' ρ : G, f ρ‖) + ‖∑' ρ : BoundaryBudgetStrip, g ρ‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ (C * x ^ ((1 : ℝ) / 16 - 1) + ‖∑' ρ : G, f ρ‖) +
          A * x ^ ((7 : ℝ) / 8 - 1) := add_le_add (add_le_add_right hV _) hg
      _ ≤ (1 - A) * x ^ ((7 : ℝ) / 8 - 1) + A * x ^ ((7 : ℝ) / 8 - 1) :=
        add_le_add_right hx _
      _ = _ := by ring
  exact (le_abs_self _).trans (by
    simpa only [show (7 : ℝ) / 8 - 1 = -(1 : ℝ) / 8 by norm_num] using htotal)

end Zeta23.Step4Compression.Weighted.S2
