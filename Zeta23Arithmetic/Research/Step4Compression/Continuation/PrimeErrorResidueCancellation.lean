import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorClosedEndpoint

/-! A zero shared by several characters contributes its net signed residue.
Cancellation of this residue on the right of a line suffices for the
corresponding power estimate, even when individual zeros are present there. -/

noncomputable section
open Real Complex DirichletCharacter Filter Set
open scoped Topology
open Zeta23.RHReference Zeta23.Step4Compression.Analytic.Perron
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1 Zeta23.Step4Compression.Weighted.S2

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

private def residueCoefficient (d : Nat.Primes) (j : PrimeErrorZeroOccurrence d) : ℂ :=
  primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j-1))

private theorem summable_occurrence_powers (d : Nat.Primes) {x : ℝ} (hx : 1 ≤ x) :
    Summable fun j => residueCoefficient d j * (x : ℂ) ^ (primeErrorZero d j-1) := by
  apply (summable_primeError_zero_residue_norm d).of_norm_bounded
  intro j
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Real.rpow_le_one_of_one_le_of_nonpos hx
  rw [Complex.sub_re,Complex.one_re]
  exact sub_nonpos.mpr j.1.2.2.le

/-- All signed occurrences strictly to the right of θ sum to zero whenever
the net arithmetic residue vanishes at every such location. -/
theorem primeError_right_residue_subseries_eq_zero (d : Nat.Primes) {x θ : ℝ} (hx : 1 ≤ x)
    (cancel : ∀ ρ : ℂ, θ < ρ.re → weightedResidue d ρ = 0) :
    (∑' j : {j : PrimeErrorZeroOccurrence d // θ < (primeErrorZero d j).re},
      primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j-1)) *
        (x : ℂ) ^ (primeErrorZero d j-1)) = 0 := by
  classical
  let S := {j : PrimeErrorZeroOccurrence d | θ < (primeErrorZero d j).re}
  let f := fun j => residueCoefficient d j * (x : ℂ) ^ (primeErrorZero d j-1)
  have hf : Summable f := summable_occurrence_powers d hx
  change (∑' j : S, f j) = 0
  rw [tsum_subtype S f,(hf.indicator S).tsum_sigma]
  trans ∑' _p : {z : ℂ // 0 < z.re ∧ z.re < 1}, (0 : ℂ)
  · apply tsum_congr
    intro p
    rw [tsum_fintype,Fintype.sum_sigma]
    by_cases hp : θ < p.1.re
    · have hs : ∀ χ k, ⟨p,χ,k⟩ ∈ S := fun _ _ => hp
      simp only [Set.indicator_of_mem (hs _ _)]
      change (∑ χ : DirichletCharacter ℂ 18480, ∑ k : PrimeErrorMultiplicity d p.1 χ,
        primeErrorOccurrenceWeight k / (p.1 * (p.1-1)) * (x : ℂ) ^ (p.1-1)) = 0
      simp_rw [← Finset.sum_mul]
      rw [primeError_occurrences_at,cancel _ hp,zero_mul]
    · have hn : ∀ χ k, ⟨p,χ,k⟩ ∉ S := fun _ _ => hp
      simp only [Set.indicator_of_notMem (hn _ _),Finset.sum_const_zero]
  · simp

/-- The arithmetic contour may be bounded after dropping all jointly
canceling right-hand sites. The constant depends only on the chosen prime. -/
theorem primeError_bound_of_weighted_residue_cancellation (hNV : SevenEighthsNonvanishing)
    (d : Nat.Primes) (hd : AllowedPrime d) {θ : ℝ} (hθ : 1/16 ≤ θ)
    (cancel : ∀ ρ : ℂ, θ < ρ.re → weightedResidue d ρ = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → |primeError (d : ℕ) 18480 x| ≤ K*x^(θ-1) := by
  classical
  let G := {j : PrimeErrorZeroOccurrence d | (primeErrorZero d j).re ≤ θ}
  have hm := (summable_primeError_zero_residue_norm d).subtype G
  obtain ⟨hd7,hcop⟩ := allowed_prime_facts hd
  obtain ⟨B,hB,line⟩ := primeErrorPerron_sixteenth_line hNV (d:ℕ) 18480 hd7 hcop
  let C := ‖1 / (2 * (Real.pi : ℂ))‖ * B
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hB
  have hmass : 0 ≤ ∑' j : G, ‖residueCoefficient d j‖ := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨C + ∑' j : G, ‖residueCoefficient d j‖ + 1, by linarith, fun x hx => ?_⟩
  let V := VerticalIntegral' (primeErrorPerronIntegrand (d : ℕ) 18480 x) (1/16)
  have bound : ‖V‖ ≤ C * x^((1 : ℝ)/16-1) := by
    dsimp only [V]
    rw [verticalIntegral'_eq_height_integral,norm_mul,show (1:ℝ)/16-1 = -(15/16) by norm_num]
    simpa only [C,mul_assoc] using mul_le_mul_of_nonneg_left (line x (by linarith)).2
      (norm_nonneg (1 / (2 * (Real.pi : ℂ))))
  let f := fun j => residueCoefficient d j * (x : ℂ) ^ (primeErrorZero d j-1)
  have hf : Summable f := summable_occurrence_powers d hx
  have hbad : (∑' j : ↑Gᶜ, f j) = 0 := by
    have hc : Gᶜ = {j : PrimeErrorZeroOccurrence d | θ < (primeErrorZero d j).re} := by
      apply Set.ext
      intro j
      change (¬ (primeErrorZero d j).re ≤ θ) ↔ θ < (primeErrorZero d j).re
      exact not_le
    rw [hc]
    exact primeError_right_residue_subseries_eq_zero d hx cancel
  have split := hf.tsum_subtype_add_tsum_subtype_compl G
  rw [hbad,add_zero] at split
  have hformula := primeError_centered_character_formula hNV d hd hx
  change (primeError (d : ℕ) 18480 x : ℂ) = V + ∑' j, f j at hformula
  rw [← split] at hformula
  have hb := boundary_bound_of_residues (fun j : G => primeErrorZero d j)
    (fun j : G => residueCoefficient d j) hx hθ hC (fun j => j.2) hm hformula bound
  rw [Complex.norm_real,Real.norm_eq_abs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))

/-- The four full-range population results only need net cancellation above
one half for the allowed primes. -/
theorem full_populations_of_weighted_residue_cancellation (hNV : SevenEighthsNonvanishing)
    (cancel : ∀ d : Nat.Primes, AllowedPrime d → ∀ ρ : ℂ, 1/2 < ρ.re → weightedResidue d ρ = 0) :
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target := by
  apply m50_population_targets
  intro d hd η hη
  obtain ⟨K,hK,hu⟩ := primeError_bound_of_weighted_residue_cancellation hNV d hd (θ := 1/2)
    (by norm_num) (cancel d hd)
  obtain ⟨B,hB⟩ := eventual_strict_power_gap (η-1/2) (1/2-1) K (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop B] with x hx hxB
  rw [show -(1:ℝ)/2+η = η-1/2 by ring]
  exact ((le_abs_self _).trans (hu x hx)).trans (hB x hxB).le

end Zeta23Arithmetic.Research.Step4Compression.Continuation
