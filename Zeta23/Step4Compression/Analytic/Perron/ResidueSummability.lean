import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute summability of the smoothed Perron zero residues. The numerical
input bounds total multiplicity in unit height bands. The index type can list
zero occurrences individually, or record coincident zeros with their weights. -/

noncomputable section
open Real Set
open scoped BigOperators
namespace Zeta23.Step4Compression.Analytic.Perron

/-- Symmetric unit height band, including ordinates of both signs. -/
def zeroHeightBand (z : ℂ) : ℕ := ⌊|z.im|⌋₊

private abbrev unitBand {ι : Type*} (ρ : ι → ℂ) (n : ℕ) : Set ι :=
  {i | zeroHeightBand (ρ i) = n}

private theorem band_denominator_lower {z : ℂ} (hl : 1/8 ≤ z.re) (hu : z.re ≤ 7/8) :
    (((zeroHeightBand z : ℕ) : ℝ) + 2)^2 / 289 ≤ ‖z*(z-1)‖ := by
  have hband : (zeroHeightBand z : ℝ) ≤ |z.im| := Nat.floor_le (abs_nonneg _)
  have hz : (zeroHeightBand z : ℝ)+2 ≤ 17*‖z‖ := by
    linarith only [hband,Complex.abs_im_le_norm z,hl,
      (le_abs_self z.re).trans (Complex.abs_re_le_norm z)]
  have him : |z.im| ≤ ‖z-1‖ := by simpa using Complex.abs_im_le_norm (z-1)
  have hre : 1-z.re ≤ ‖z-1‖ := by
    have hh := (neg_le_abs (z-1).re).trans (Complex.abs_re_le_norm (z-1))
    simpa [sub_eq_add_neg,add_comm] using hh
  have hw : (zeroHeightBand z : ℝ)+2 ≤ 17*‖z-1‖ := by linarith only [hband,him,hre,hu]
  have hprod := mul_le_mul hz hw
    (by positivity : 0 ≤ (zeroHeightBand z : ℝ)+2) (by positivity : 0≤17*‖z‖)
  rw [norm_mul]
  nlinarith only [hprod]

/-- A logarithmic unit-band count implies summability of all weighted residue
majorants. In applications, use absolute multiplicities (or unit weights on
occurrences) for log-derivative poles from every character involved. -/
theorem summable_smoothed_residue_of_unit_count {ι : Type*}
    (ρ : ι → ℂ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hstrip : ∀ i, 1/8 ≤ (ρ i).re ∧ (ρ i).re ≤ 7/8)
    [∀ n : ℕ, Fintype {i : ι // zeroHeightBand (ρ i) = n}]
    {K : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ n : ℕ, ∑ i : {i : ι // zeroHeightBand (ρ i) = n}, w i ≤
      K * log ((n : ℝ)+2)) :
    Summable (fun i => w i / ‖ρ i*(ρ i-1)‖) := by
  classical
  have part (i : ι) : ∃! n, i ∈ unitBand ρ n :=
    ⟨zeroHeightBand (ρ i), rfl, fun _ h => h.symm⟩
  apply (summable_partition (s:=unitBand ρ) (fun i => div_nonneg (hw i) (norm_nonneg _)) part).2
  constructor
  · intro n
    change Summable (fun i : {i : ι // zeroHeightBand (ρ i) = n} => w i / ‖ρ i*(ρ i-1)‖)
    exact (hasSum_fintype _).summable
  have hs : Summable (fun n : ℕ => ((n:ℝ)+2)^(-(3/2):ℝ)) := by
    have hh := (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^(-(3/2):ℝ)) 2).2
      (Real.summable_nat_rpow.mpr (by norm_num))
    simpa using hh
  apply Summable.of_nonneg_of_le (fun n => tsum_nonneg fun i => div_nonneg (hw _) (norm_nonneg _))
    (fun n => ?_) (hs.mul_left (578*K))
  change (∑' i : {i : ι // zeroHeightBand (ρ i) = n}, w i / ‖ρ i * (ρ i-1)‖) ≤ _
  rw [tsum_fintype]
  let t : ℝ := (n:ℝ)+2
  have ht : 0<t := by dsimp [t]; positivity
  have hterm (i : {i : ι // zeroHeightBand (ρ i) = n}) :
      w i / ‖ρ i*(ρ i-1)‖ ≤ w i * (289 / t^2) := by
    have hb := band_denominator_lower (hstrip i).1 (hstrip i).2
    rw [i.property] at hb
    change t^2/289 ≤ ‖ρ i*(ρ i-1)‖ at hb
    have hpos : 0<t^2/289 := by positivity
    calc
      _ ≤ w i / (t^2/289) := div_le_div_of_nonneg_left (hw i) hpos hb
      _ = _ := by rw [div_div_eq_mul_div, mul_div_assoc]
  calc
    _ ≤ ∑ i : {i : ι // zeroHeightBand (ρ i) = n}, w i * (289 / t^2) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : {i : ι // zeroHeightBand (ρ i) = n}, w i) * (289 / t^2) :=
      (Finset.sum_mul ..).symm
    _ ≤ (K * log t) * (289 / t^2) := mul_le_mul_of_nonneg_right (hcount n) (by positivity)
    _ ≤ (K * (t^(1/2:ℝ)/(1/2))) * (289/t^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_rpow_div ht.le (by norm_num)) hK) (by positivity)
    _ = 578*K*t^(-(3/2):ℝ) := by
      have hh : t^(1/2:ℝ)/t^2 = t^(-(3/2):ℝ) := by
        rw [show -(3/2:ℝ) = 1/2-2 by ring,Real.rpow_sub ht]
        norm_num
      rw [← hh]
      ring

/-- A cardinality count suffices when every zero is indexed with its
multiplicity and the coefficients per occurrence are bounded. This proves
absolute convergence before combining any terms that might cancel. -/
theorem summable_norm_residue_of_cardinality_count {ι : Type*}
    (ρ a : ι → ℂ) (hstrip : ∀ i, 1/8 ≤ (ρ i).re ∧ (ρ i).re ≤ 7/8)
    [∀ n : ℕ, Fintype {i : ι // zeroHeightBand (ρ i) = n}]
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (ha : ∀ i, ‖a i‖ ≤ B)
    (hcount : ∀ n : ℕ, (Fintype.card {i : ι // zeroHeightBand (ρ i) = n} : ℝ) ≤
      K * log ((n : ℝ)+2)) :
    Summable (fun i => ‖a i / (ρ i*(ρ i-1))‖) := by
  classical
  simp only [norm_div]
  apply summable_smoothed_residue_of_unit_count ρ (fun i => ‖a i‖)
    (fun i => norm_nonneg _) hstrip (mul_nonneg hB hK)
  intro n
  calc
    _ ≤ ∑ _i : {i : ι // zeroHeightBand (ρ i) = n}, B :=
      Finset.sum_le_sum fun i _ => ha i
    _ = B * (Fintype.card {i : ι // zeroHeightBand (ρ i) = n} : ℝ) := by
      simp [mul_comm]
    _ ≤ B * (K * log ((n : ℝ)+2)) := mul_le_mul_of_nonneg_left (hcount n) hB
    _ = _ := (mul_assoc ..).symm

end Zeta23.Step4Compression.Analytic.Perron
