import Zeta23.Step4Compression.Analytic.Perron.RectangleSequence
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorGoodHeights
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorResidueExhaustion
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorSixteenthLine
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorRightLineComplex
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50Population

/-! Shift the centered arithmetic ramp across all nontrivial zeros in its
character sum and include the closed 1/8 error exponent. -/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
open Zeta23.RHReference Zeta23.Step4Compression.Analytic.Perron
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted.S1 Zeta23.Step4Compression.Weighted.S2

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The arithmetic error with its actual logarithmic-derivative constant,
the normalized 1/16 integral, and the complete signed occurrence series. -/
theorem primeError_centered_character_formula (hNV : SevenEighthsNonvanishing)
    (d : Nat.Primes) (hd : AllowedPrime d) {x : ℝ} (hx : 1 ≤ x) :
    (primeError (d : ℕ) 18480 x : ℂ) =
      VerticalIntegral' (primeErrorPerronIntegrand (d : ℕ) 18480 x) (1/16) +
        ∑' j, primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j-1)) *
          (x : ℂ) ^ (primeErrorZero d j-1) := by
  obtain ⟨hm,hc⟩ := allowed_prime_facts hd
  obtain ⟨T,hTendsto,hT,hborder,edges⟩ := primeErrorPerron_good_heights hNV d hm hc
  obtain ⟨bottom,top⟩ := edges x hx
  have hx0 : 0 < x := by linarith
  obtain ⟨_,_,left⟩ := primeErrorPerron_sixteenth_line hNV (d : ℕ) 18480 hm hc
  let f := primeErrorPerronIntegrand (d : ℕ) 18480 x
  have hVert := tendsto_rectangle_integral_of_height_sequence f (1/16) 2 T hTendsto
    (primeError_integrable_right (d : ℕ) 18480 hm hc x hx0) (left x hx0).1 bottom top
  have hZeros := primeError_symmetric_residues_tendsto d hx T hT hTendsto
    (primeError_zero_strip_of_seven_eighths hNV d)
  let c : ℂ := (Real.log x : ℂ) / (Nat.totient 18480 : ℂ) + logDerivMean (d : ℕ) 18480 1
  have hcst : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hResid := hcst.add hZeros
  have hShift := tendsto_nhds_unique hVert (hResid.congr' (Eventually.of_forall fun n =>
    (primeErrorPerron_rectangle_eq_zero_sum d hx0
      (by norm_num [Complex.mul_re]) (by norm_num [Complex.mul_re])
      (by simp [Complex.mul_im]; linarith [hT n])
      (primeError_symmetric_one_inside (hT n)) (hborder n)).symm))
  dsimp only [f,c] at hShift
  rw [primeError_complex_right_line (d : ℕ) 18480 hm hc x hx0] at hShift
  linear_combination hShift

/-- Any upper bound θ on the participating occurrence locations gives the
closed decay exponent θ−1 with a constant depending on the prime. -/
theorem primeError_bound_of_character_locations (hNV : SevenEighthsNonvanishing)
    (d : Nat.Primes) (hd : AllowedPrime d) {θ : ℝ} (hθ : 1/16 ≤ θ)
    (loc : ∀ j, (primeErrorZero d j).re ≤ θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → |primeError (d : ℕ) 18480 x| ≤ K*x^(θ-1) := by
  obtain ⟨hm,hc⟩ := allowed_prime_facts hd
  obtain ⟨B,hB,line⟩ := primeErrorPerron_sixteenth_line hNV (d : ℕ) 18480 hm hc
  let a := fun j => primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j-1))
  let C := ‖1 / (2 * (Real.pi : ℂ))‖ * B
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hB
  have ha : 0 ≤ ∑' j, ‖a j‖ := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨C + ∑' j, ‖a j‖ + 1, by linarith, fun x hx => ?_⟩
  let V := VerticalIntegral' (primeErrorPerronIntegrand (d : ℕ) 18480 x) (1/16)
  have bound : ‖V‖ ≤ C * x^((1 : ℝ)/16-1) := by
    dsimp only [V]
    rw [verticalIntegral'_eq_height_integral, norm_mul]
    rw [show (1:ℝ)/16-1 = -(15/16) by norm_num]
    simpa only [C,mul_assoc] using mul_le_mul_of_nonneg_left (line x (by linarith)).2
      (norm_nonneg (1 / (2 * (Real.pi : ℂ))))
  have h := boundary_bound_of_residues (primeErrorZero d) a hx hθ hC loc
    (summable_primeError_zero_residue_norm d) (V := V) (primeError_centered_character_formula hNV d hd hx) bound
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _))

/-- The sharp restricted population result includes κ=9/8. -/
theorem populations_at_closed_eighth (hNV : SevenEighthsNonvanishing) :
    (∀ κ : ℝ, 9/8 ≤ κ → CountRich {d | Good κ d}) ∧
    (∀ β T : ℝ, 7/8 < β → β < 1 → 0 ≤ T → ∃ d : Nat.Primes,
      AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d:ℕ) 18480 x ≤ x ^ (β-1)) := by
  apply populations_of_eighth_bound
  intro d hd
  obtain ⟨K,hK,hu⟩ := primeError_bound_of_character_locations hNV d hd (θ := 7/8) (by norm_num)
    (fun j => (primeError_zero_strip_of_seven_eighths hNV d j).2)
  exact ⟨K,hK, (eventually_ge_atTop (1:ℝ)).mono fun x hx => by
    simpa only [show (7/8-1:ℝ) = -1/8 by norm_num] using hu x hx⟩

/-- All four full-range population receivers additionally follow under a
critical-line upper bound on the participating character-zero occurrences. -/
theorem full_populations_of_character_critical_line (hNV : SevenEighthsNonvanishing)
    (critical : ∀ (d : Nat.Primes), AllowedPrime d → ∀ j, (primeErrorZero d j).re ≤ 1/2) :
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target := by
  apply m50_population_targets
  intro d hd η hη
  obtain ⟨K,hK,hu⟩ := primeError_bound_of_character_locations hNV d hd (θ := 1/2)
    (by norm_num) (critical d hd)
  obtain ⟨B,hB⟩ := eventual_strict_power_gap (η-1/2) (1/2-1) K (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop B] with x hx hxB
  rw [show -(1:ℝ)/2+η = η-1/2 by ring]
  exact ((le_abs_self _).trans (hu x hx)).trans (hB x hxB).le

end Zeta23Arithmetic.Research.Step4Compression.Continuation
