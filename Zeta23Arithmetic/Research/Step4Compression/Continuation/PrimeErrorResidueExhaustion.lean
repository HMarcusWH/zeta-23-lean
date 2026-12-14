import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorPerronZeros
import Zeta23Arithmetic.Research.Step4Compression.Continuation.CharacterZeroBandCount

/-! Identify the finite contour sums with restrictions of the globally
summable signed zero-occurrence series. Rectangles can exhaust the zeros
along an arbitrary sequence of heights. -/

noncomputable section
open Complex DirichletCharacter Filter Set
open scoped Topology
open Zeta23.OPICATerminal.Weighted

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Each multiplicity index really belongs to an arithmetic zero site. -/
theorem primeErrorZero_is_site (d : Nat.Primes) (j : PrimeErrorZeroOccurrence d) :
    primeErrorZeroSite d (primeErrorZero d j) := by
  let ρ := primeErrorZero d j
  have hz {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
      (k : Fin (analyticOrderNatAt (entireL χ) ρ)) : entireL χ ρ = 0 := by
    by_contra hn
    have h := (tendsto_sub_mul_logDeriv_entireL (s := ρ) χ).1.mpr hn
    exact (Nat.not_lt_zero k.1) (h ▸ k.isLt)
  use j.2.1
  cases h : j.2.2 with
  | inl k => exact Or.inl (hz _ k)
  | inr k => exact Or.inr (hz _ k)

private abbrev RectangleCodes (d : Nat.Primes) (z w : ℂ) (hOne : Rectangle z w ∈ 𝓝 (1:ℂ)) :=
  (p : primeErrorRectangleSites d z w hOne) × (χ : DirichletCharacter ℂ 18480) ×
    PrimeErrorMultiplicity d p.1 χ

private def rectangleOccurrenceEmbedding (d : Nat.Primes) {z w : ℂ}
    (hleft : 0 < z.re) (hre : z.re ≤ w.re) (hOne : Rectangle z w ∈ 𝓝 (1:ℂ)) :
    RectangleCodes d z w hOne ↪ PrimeErrorZeroOccurrence d := by
  have strip (p : primeErrorRectangleSites d z w hOne) : 0 < p.1.re ∧ p.1.re < 1 := by
    obtain ⟨hb,χ,hs⟩ := (mem_primeErrorRectangleSites d).mp p.2
    have hr := hb.1
    rw [uIcc_of_le hre] at hr
    refine ⟨hleft.trans_le hr.1, lt_of_not_ge ?_⟩
    intro hg
    exact hs.elim (entireL_ne_zero χ hg) (entireL_ne_zero _ hg)
  let embed : RectangleCodes d z w hOne → PrimeErrorZeroOccurrence d :=
    fun c => ⟨⟨c.1.1,strip c.1⟩,c.2⟩
  let lift (j : PrimeErrorZeroOccurrence d)
      (h : j.1.1 ∈ primeErrorRectangleSites d z w hOne) : RectangleCodes d z w hOne := ⟨⟨j.1.1,h⟩,j.2⟩
  refine ⟨embed, fun a b he => ?_⟩
  have ha : (embed a).1.1 ∈ primeErrorRectangleSites d z w hOne := a.1.2
  obtain hf := congrArg (fun j : {j : PrimeErrorZeroOccurrence d //
    j.1.1 ∈ primeErrorRectangleSites d z w hOne} => lift j.1 j.2)
    (show (⟨embed a,ha⟩ : {j : PrimeErrorZeroOccurrence d // j.1.1 ∈ primeErrorRectangleSites d z w hOne}) =
      ⟨embed b,b.1.2⟩ from Subtype.ext he)
  exact hf

/-- The finite subset of global occurrences lying in the rectangle. -/
def primeErrorRectangleOccurrences (d : Nat.Primes) {z w : ℂ}
    (hleft : 0 < z.re) (hre : z.re ≤ w.re) (hOne : Rectangle z w ∈ 𝓝 (1:ℂ)) :
    Finset (PrimeErrorZeroOccurrence d) :=
  Finset.univ.map (rectangleOccurrenceEmbedding d hleft hre hOne)

@[simp] theorem mem_primeErrorRectangleOccurrences (d : Nat.Primes) {z w : ℂ}
    {hleft : 0 < z.re} {hre : z.re ≤ w.re} {hOne : Rectangle z w ∈ 𝓝 (1:ℂ)}
    (j : PrimeErrorZeroOccurrence d) :
    j ∈ primeErrorRectangleOccurrences d hleft hre hOne ↔ primeErrorZero d j ∈ Rectangle z w := by
  classical
  rw [primeErrorRectangleOccurrences,Finset.mem_map]
  constructor
  · rintro ⟨c,_,rfl⟩
    exact ((mem_primeErrorRectangleSites d).mp c.1.2).1
  · intro h
    let c : RectangleCodes d z w hOne :=
      ⟨⟨j.1.1,(mem_primeErrorRectangleSites d).mpr ⟨h,primeErrorZero_is_site d j⟩⟩,j.2⟩
    exact ⟨c,Finset.mem_univ _,rfl⟩

/-- Signed coincident contributions in the global index reproduce exactly the
site-by-site sum obtained from the finite contour integral. -/
theorem primeError_rectangle_occurrence_sum (d : Nat.Primes) (x : ℝ) {z w : ℂ}
    (hleft : 0 < z.re) (hre : z.re ≤ w.re) (hOne : Rectangle z w ∈ 𝓝 (1:ℂ)) :
    (∑ j ∈ primeErrorRectangleOccurrences d hleft hre hOne, primeErrorZeroWeight d j /
      (primeErrorZero d j * (primeErrorZero d j-1)) * (x : ℂ) ^ (primeErrorZero d j-1)) =
      ∑ ρ ∈ primeErrorRectangleSites d z w hOne, weightedResidue d ρ * (x : ℂ) ^ (ρ-1) := by
  classical
  rw [primeErrorRectangleOccurrences,Finset.sum_map,Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  change (∑ ρ : primeErrorRectangleSites d z w hOne, ∑ χ : DirichletCharacter ℂ 18480,
    ∑ k : PrimeErrorMultiplicity d ρ.1 χ, primeErrorOccurrenceWeight k / (ρ.1*(ρ.1-1)) *
        (x : ℂ) ^ (ρ.1-1)) = _
  have site (ρ : ℂ) : (∑ χ : DirichletCharacter ℂ 18480, ∑ k : PrimeErrorMultiplicity d ρ χ,
      primeErrorOccurrenceWeight k / (ρ*(ρ-1)) * (x : ℂ) ^ (ρ-1)) = weightedResidue d ρ * (x : ℂ) ^ (ρ-1) := by
    rw [← primeError_occurrences_at]
    simp only [Finset.sum_mul]
  simp_rw [site]
  exact Finset.sum_coe_sort (primeErrorRectangleSites d z w hOne) (fun ρ : ℂ => weightedResidue d ρ * (x : ℂ) ^ (ρ-1))

/-- The actual finite rectangular residues approach the full countable
occurrence series when each occurrence eventually lies in the rectangles. -/
theorem primeError_rectangle_residues_tendsto (d : Nat.Primes) (x : ℝ) (z w : ℕ → ℂ)
    (hleft : ∀ n, 0 < (z n).re) (hre : ∀ n, (z n).re ≤ (w n).re)
    (hOne : ∀ n, Rectangle (z n) (w n) ∈ 𝓝 (1:ℂ))
    (hcover : ∀ j, ∀ᶠ n in atTop, primeErrorZero d j ∈ Rectangle (z n) (w n))
    (hsum : Summable fun j => primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j-1)) *
      (x : ℂ) ^ (primeErrorZero d j-1)) :
    Tendsto (fun n => ∑ ρ ∈ primeErrorRectangleSites d (z n) (w n) (hOne n),
      weightedResidue d ρ * (x : ℂ) ^ (ρ-1)) atTop
      (𝓝 (∑' j, primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j-1)) *
        (x : ℂ) ^ (primeErrorZero d j-1))) := by
  classical
  let S n := primeErrorRectangleOccurrences d (hleft n) (hre n) (hOne n)
  have he : Tendsto S atTop atTop := by
    refine tendsto_atTop.mpr fun E => (E.eventually_all).mpr fun j _ => ?_
    exact (hcover j).mono fun n hn => (mem_primeErrorRectangleOccurrences d j).mpr hn
  simp_rw [← primeError_rectangle_occurrence_sum d x (hleft _) (hre _)]
  exact hsum.hasSum.comp he

/-- One is interior to the rectangle with fixed vertical lines and symmetric
positive ordinates. -/
theorem primeError_symmetric_one_inside {t : ℝ} (ht : 0 < t) :
    Rectangle ((((1/16 : ℝ) : ℂ)) - t*I) (((2 : ℝ) : ℂ) + t*I) ∈ 𝓝 (1:ℂ) := by
  rw [rectangle_mem_nhds_iff, mem_reProdIm]
  have hRe : ((((1/16 : ℝ) : ℂ)) - t*I).re < (((2 : ℝ) : ℂ) + t*I).re := by
    norm_num [Complex.mul_re]
  have hIm : ((((1/16 : ℝ) : ℂ)) - t*I).im < (((2 : ℝ) : ℂ) + t*I).im := by
    simp [Complex.mul_im]; linarith
  rw [uIoo_of_lt hRe, uIoo_of_lt hIm]
  norm_num [Complex.mul_re,Complex.mul_im,ht]

/-- Every arithmetic occurrence in the reflected seven-eighths strip
eventually enters the symmetric contours. Absolute summability follows from
the unconditional character zero count. -/
theorem primeError_symmetric_residues_tendsto (d : Nat.Primes) {x : ℝ} (hx : 1 ≤ x)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hTendsto : Tendsto T atTop atTop)
    (hstrip : ∀ j, 1/8 ≤ (primeErrorZero d j).re ∧ (primeErrorZero d j).re ≤ 7/8) :
    Tendsto (fun n => ∑ ρ ∈ primeErrorRectangleSites d ((((1/16 : ℝ) : ℂ)) - T n*I)
      (((2 : ℝ) : ℂ) + T n*I) (primeError_symmetric_one_inside (hT n)),
        weightedResidue d ρ * (x : ℂ) ^ (ρ-1)) atTop
      (𝓝 (∑' j, primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j-1)) *
        (x : ℂ) ^ (primeErrorZero d j-1))) := by
  apply primeError_rectangle_residues_tendsto d x _ _
    (fun n => by norm_num [Complex.mul_re]) (fun n => by norm_num [Complex.mul_re])
  · intro j
    filter_upwards [hTendsto.eventually_ge_atTop |(primeErrorZero d j).im|] with n hn
    have hab := abs_le.mp hn
    have hσ := hstrip j
    change (primeErrorZero d j).re ∈ Set.uIcc _ _ ∧ (primeErrorZero d j).im ∈ Set.uIcc _ _
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re, Complex.mul_re,Complex.I_re,
      Complex.ofReal_im,Complex.I_im,mul_zero,sub_zero,add_zero,Complex.sub_im,
      Complex.add_im,Complex.mul_im,mul_one,zero_add,zero_sub]
    rw [uIcc_of_le (by norm_num : (1/16:ℝ) ≤ 2),uIcc_of_le (by linarith [hT n] : -T n ≤ T n)]
    exact ⟨⟨by linarith [hσ.1],by linarith [hσ.2]⟩,hab⟩
  · apply (summable_primeError_zero_residue_norm d).of_norm_bounded
    intro j
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hx)]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply Real.rpow_le_one_of_one_le_of_nonpos hx
    rw [Complex.sub_re,Complex.one_re]
    linarith [(hstrip j).2]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
