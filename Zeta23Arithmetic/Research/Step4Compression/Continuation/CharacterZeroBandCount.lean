import Zeta23Arithmetic.Research.Step4Compression.Continuation.CharacterZeroOccurrences
import Zeta23.ThmE.LocalCountChi
import Zeta23.RvM.LocalCount

/-! Multiplicity in the absolute-height bands of the centered prime error,
including principal and imprimitive characters and both endpoints at integers. -/

noncomputable section
open Filter Real
open Zeta23.Step4Compression.Analytic.Perron
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Source windows use `(t,t+1]`. The extra positive window covers a zero
with ordinate exactly `n`, also when the absolute band starts at zero. -/
private theorem three_window_sum (w : ℂ → ℕ) (W : ℝ → Finset ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hw : ∀ t, ((∑ z ∈ W t, w z : ℕ) : ℝ) ≤ A * Real.log (|t| + 3))
    (n : ℕ) (S : Finset ℂ) (hs : ∀ z ∈ S, ⌊|z.im|⌋₊ = n)
    (hmem : ∀ z ∈ S, w z ≠ 0 → ∀ t : ℝ, t < z.im → z.im ≤ t + 1 → z ∈ W t) :
    ((∑ z ∈ S, w z : ℕ) : ℝ) ≤ 6*A*Real.log ((n : ℝ)+2) := by
  classical
  let a := (n : ℝ) - 1
  let b := (n : ℝ)
  let c := -(n : ℝ) - 1
  have sub : S.filter (fun z => w z ≠ 0) ⊆ W a ∪ W b ∪ W c := by
    intro z hz
    obtain ⟨hz,hpos⟩ := Finset.mem_filter.mp hz
    have hl := Nat.floor_le (abs_nonneg z.im)
    have hr := Nat.lt_floor_add_one |z.im|
    rw [hs z hz] at hl hr
    simp only [Finset.mem_union]
    rcases le_or_gt 0 z.im with hp | hp
    · rw [abs_of_nonneg hp] at hl hr
      rcases le_or_gt z.im (n : ℝ) with h | h
      · exact Or.inl (Or.inl (hmem z hz hpos a (by dsimp [a]; linarith) (by dsimp [a]; linarith)))
      · exact Or.inl (Or.inr (hmem z hz hpos b h hr.le))
    · rw [abs_of_neg hp] at hl hr
      exact Or.inr (hmem z hz hpos c (by dsimp [c]; linarith) (by dsimp [c]; linarith))
  have cut (u v : Finset ℂ) : ∑ z ∈ u ∪ v, w z ≤ (∑ z ∈ u, w z) + ∑ z ∈ v, w z := by
    have H := Finset.sum_union_inter (s₁ := u) (s₂ := v) (f := w)
    omega
  have hsum : ∑ z ∈ S, w z ≤ (∑ z ∈ W a, w z) + (∑ z ∈ W b, w z) + ∑ z ∈ W c, w z := by
    calc _ = ∑ z ∈ S.filter (fun z => w z ≠ 0), w z := (Finset.sum_filter_ne_zero _).symm
         _ ≤ ∑ z ∈ W a ∪ W b ∪ W c, w z := Finset.sum_le_sum_of_subset sub
         _ ≤ _ := (cut _ _).trans (Nat.add_le_add_right (cut _ _) _)
  have hl (t : ℝ) (ht : |t| ≤ (n : ℝ)+1) : Real.log (|t|+3) ≤ 2*Real.log ((n : ℝ)+2) := by
    calc Real.log (|t|+3) ≤ Real.log (((n : ℝ)+2)^2) :=
           Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])
         _ = _ := by rw [Real.log_pow]; norm_num
  have h0 : 0 ≤ (n : ℝ) := by positivity
  have h (t : ℝ) (ht : |t| ≤ (n : ℝ)+1) := (hw t).trans (mul_le_mul_of_nonneg_left (hl t ht) hA)
  have ha := h a (abs_le.mpr ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩)
  have hb := h b (abs_le.mpr ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩)
  have hc := h c (abs_le.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩)
  calc _ ≤ (((∑ z ∈ W a, w z : ℕ):ℝ) + ((∑ z ∈ W b, w z : ℕ):ℝ) + ((∑ z ∈ W c, w z : ℕ):ℝ)) := by exact_mod_cast hsum
       _ ≤ _ := by linarith

/- Conductor one contributes the zeta zeros, with exactly the same order. -/
private theorem primitive_unit_windows {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) :
    (∀ t : ℝ, (Zeta23.ThmE.zerosInL χ t (t+1)).Finite) ∧
    (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (Zeta23.ThmE.NcountL χ t (t+1) : ℝ) ≤ A * Real.log (|t|+3)) := by
  by_cases h : q = 1
  · subst q
    have hw (t : ℝ) : Zeta23.ThmE.zerosInL χ t (t+1) = Zeta23.zerosIn t (t+1) := by
      simp only [Zeta23.ThmE.zerosInL, Zeta23.ThmE.IsNontrivialZeroL,
        DirichletCharacter.LFunction_modOne_eq, Zeta23.zerosIn, Zeta23.IsNontrivialZero]
    have hc (t : ℝ) : Zeta23.ThmE.NcountL χ t (t+1) = Zeta23.Ncount t (t+1) := by
      simp only [Zeta23.ThmE.NcountL, hw, Zeta23.ThmE.zeroMultL, DirichletCharacter.LFunction_modOne_eq,
        Zeta23.Ncount, Zeta23.zeroMult]
    exact ⟨fun t => hw t ▸ Zeta23.zerosIn_finite t (t+1), by simpa only [hc] using Zeta23.RvM.zeta_local_zero_count⟩
  · have hq : 1 < q := by have := NeZero.pos q; omega
    exact ⟨fun t => Zeta23.ThmE.LSeam_finite_window hq hp t (t+1), Zeta23.ThmE.localCountChi hq hp⟩

private theorem entireL_partial_band_count {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (S : Finset ℂ),
      (∀ z ∈ S, (0 < z.re ∧ z.re < 1) ∧ ⌊|z.im|⌋₊ = n) →
      ((∑ z ∈ S, analyticOrderNatAt (entireL χ) z : ℕ) : ℝ) ≤ C * Real.log ((n : ℝ)+2) := by
  classical
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  obtain ⟨hf,A,hA,hcount⟩ := primitive_unit_windows ψ χ.primitiveCharacter_isPrimitive
  let W := fun t => (hf t).toFinset
  let w := Zeta23.ThmE.zeroMultL ψ
  have hw (t : ℝ) : ((∑ z ∈ W t, w z : ℕ) : ℝ) ≤ A*Real.log (|t|+3) := by
    have h := hcount t
    unfold Zeta23.ThmE.NcountL at h
    rw [finsum_mem_eq_finite_toFinset_sum _ (hf t)] at h
    exact h
  refine ⟨6*A, by linarith, fun n S hs => ?_⟩
  have h1 {z : ℂ} (hz : z.re < 1) : z ≠ 1 := fun e => by simp [e] at hz
  have he : ∑ z ∈ S, analyticOrderNatAt (entireL χ) z = ∑ z ∈ S, w z :=
    Finset.sum_congr rfl fun z hz => order_entireL_eq_primitive χ (hs z hz).1.1 (h1 (hs z hz).1.2)
  rw [he]
  apply three_window_sum w W (by linarith : 0 ≤ A) hw n S (fun z hz => (hs z hz).2)
  intro z hz hpos t ht ht'
  apply (hf t).mem_toFinset.mpr
  refine ⟨⟨?_, (hs z hz).1⟩, ht, ht'⟩
  by_contra hn
  have ha : AnalyticAt ℂ ψ.LFunction z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [eventually_ne_nhds (h1 (hs z hz).1.2)] with y hy
    exact DirichletCharacter.differentiableAt_LFunction ψ y (.inl hy)
  exact hpos (by simp [w, Zeta23.ThmE.zeroMultL, ha.analyticOrderAt_eq_zero.mpr hn])

/-- The signed unit-height occurrences of the fixed and quadratically twisted
characters have logarithmic cardinality, with multiplicity at common sites. -/
theorem primeError_occurrence_band_card_le_log (d : Nat.Primes) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, (Fintype.card {j : PrimeErrorZeroOccurrence d //
      zeroHeightBand (primeErrorZero d j) = n} : ℝ) ≤ K * Real.log ((n : ℝ)+2) := by
  classical
  let Ch := DirichletCharacter ℂ 18480
  choose C hC bound using (fun χ : Ch => entireL_partial_band_count χ)
  choose D hD twistBound using (fun χ : Ch => entireL_partial_band_count (quadTwist χ (d : ℕ)))
  refine ⟨∑ χ : Ch, (C χ + D χ), Finset.sum_nonneg (fun χ _ => add_nonneg (hC χ) (hD χ)), fun n => ?_⟩
  let Band := {j : PrimeErrorZeroOccurrence d // zeroHeightBand (primeErrorZero d j) = n}
  let S : Finset ℂ := Finset.univ.image fun j : Band => primeErrorZero d j.1
  have hs : ∀ z ∈ S, (0 < z.re ∧ z.re < 1) ∧ ⌊|z.im|⌋₊ = n := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨j.1.1.2, j.2⟩
  let Codes := (z : S) × (χ : Ch) × PrimeErrorMultiplicity d z.1 χ
  let enc : Band → Codes := fun j =>
    ⟨⟨primeErrorZero d j.1, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩, j.1.2⟩
  let dec : Codes → PrimeErrorZeroOccurrence d := fun j => ⟨⟨j.1.1,(hs j.1.1 j.1.2).1⟩,j.2⟩
  have hb : Fintype.card Band ≤ Fintype.card Codes :=
    Fintype.card_le_of_injective enc fun a b h => Subtype.ext (congrArg dec h)
  let f := fun (χ : Ch) (z : ℂ) => analyticOrderNatAt (entireL χ) z
  let g := fun (χ : Ch) (z : ℂ) => analyticOrderNatAt (entireL (quadTwist χ (d : ℕ))) z
  have hc : Fintype.card Codes = ∑ χ : Ch, ((∑ z ∈ S, f χ z) + ∑ z ∈ S, g χ z) := by
    simp only [Codes, Fintype.card_sigma, PrimeErrorMultiplicity, Fintype.card_sum, Fintype.card_fin]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_coe_sort S (fun z : ℂ => f χ z + g χ z)
  rw [hc] at hb
  change (Fintype.card Band : ℝ) ≤ _
  calc _ ≤ (∑ χ : Ch, (((∑ z ∈ S, f χ z : ℕ) : ℝ) + ((∑ z ∈ S, g χ z : ℕ) : ℝ))) := by
             exact_mod_cast hb
       _ ≤ ∑ χ : Ch, ((C χ+D χ) * Real.log ((n : ℝ)+2)) := by
             apply Finset.sum_le_sum
             intro χ _
             rw [add_mul]
             exact add_le_add (bound χ n S hs) (twistBound χ n S hs)
       _ = _ := (Finset.sum_mul ..).symm

private theorem summable_of_band_count {ι : Type*} (ρ : ι → ℂ) (a : ι → ℝ)
    [∀ n : ℕ, Fintype {i : ι // zeroHeightBand (ρ i) = n}]
    {K w : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w) (ha : ∀ i, 0 ≤ a i)
    (hpoint : ∀ i, a i ≤ w / ‖ρ i * (ρ i-1)‖)
    (hcount : ∀ n : ℕ, (Fintype.card {i : ι // zeroHeightBand (ρ i) = n} : ℝ) ≤ K * Real.log ((n : ℝ)+2)) :
    Summable a := by
  let band := fun n : ℕ => {j : ι | zeroHeightBand (ρ j) = n}
  have part (j : ι) : ∃! n, j ∈ band n :=
    ⟨zeroHeightBand (ρ j),rfl,fun _ h => h.symm⟩
  apply (summable_partition (s := band) (fun j => ha j) part).2
  constructor
  · intro n
    change Summable (fun j : {i : ι // zeroHeightBand (ρ i) = n} => a j)
    exact (hasSum_fintype _).summable
  have hs : Summable (fun n : ℕ => (n : ℝ)^(-(3/2):ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat (hs.mul_left (4*K*w))
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  change ‖∑' j : {i : ι // zeroHeightBand (ρ i) = n}, a j.1‖ ≤ _
  have hband0 : 0 ≤ ∑ j : {i : ι // zeroHeightBand (ρ i) = n}, a j.1 :=
    Finset.sum_nonneg fun j _ => ha j.1
  rw [tsum_fintype, Real.norm_eq_abs, abs_of_nonneg hband0]
  have point (j : {i : ι // zeroHeightBand (ρ i) = n}) :
      a j.1 ≤ w / (n:ℝ)^2 := by
    have hb := Nat.floor_le (abs_nonneg (ρ j.1).im)
    change (zeroHeightBand (ρ j.1) : ℝ) ≤ |(ρ j.1).im| at hb
    rw [j.2] at hb
    have hz := hb.trans (Complex.abs_im_le_norm (ρ j.1))
    have hz' : (n : ℝ) ≤ ‖ρ j.1-1‖ := hb.trans (by simpa using Complex.abs_im_le_norm (ρ j.1-1))
    have prod : (n:ℝ)^2 ≤ ‖ρ j.1 * (ρ j.1-1)‖ := by
      rw [pow_two,norm_mul]
      exact mul_le_mul hz hz' hn0.le (norm_nonneg _)
    exact (hpoint j.1).trans (div_le_div_of_nonneg_left hw (sq_pos_of_pos hn0) prod)
  have hl : Real.log ((n:ℝ)+2) ≤ 2 * Real.log (n:ℝ) := by
    calc _ ≤ Real.log ((n:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ((n:ℝ)-2)])
         _ = _ := by rw [Real.log_pow]; norm_num
  calc _ ≤ ∑ _j : {i : ι // zeroHeightBand (ρ i) = n}, w/(n:ℝ)^2 :=
           Finset.sum_le_sum fun j _ => point j
       _ = (Fintype.card {i : ι // zeroHeightBand (ρ i) = n} : ℝ) * (w/(n:ℝ)^2) := by simp
       _ ≤ (K * (2 * ((n:ℝ)^(1/2:ℝ)/(1/2)))) * (w/(n:ℝ)^2) := by
           apply mul_le_mul_of_nonneg_right _ (div_nonneg hw (sq_nonneg _))
           exact (hcount n).trans (mul_le_mul_of_nonneg_left
             (hl.trans (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hn0.le (by norm_num : (0:ℝ)<1/2)) (by norm_num))) hK)
       _ = _ := by
           have he : (n:ℝ)^(1/2:ℝ)/(n:ℝ)^2 = (n:ℝ)^(-(3/2):ℝ) := by
             rw [show -(3/2:ℝ) = 1/2-2 by ring,Real.rpow_sub hn0]
             norm_num
           rw [← he]
           ring

/-- The actual smoothed residues are absolutely summable in the full open
critical strip. Each low band is finite, and both denominator factors have
norm at least the absolute ordinate in every higher band. -/
theorem summable_primeError_zero_residue_norm (d : Nat.Primes) :
    Summable (fun j => ‖primeErrorZeroWeight d j /
      (primeErrorZero d j * (primeErrorZero d j - 1))‖) := by
  obtain ⟨K,hK,hcount⟩ := primeError_occurrence_band_card_le_log d
  apply summable_of_band_count (primeErrorZero d) _ hK (show 0 ≤ (Nat.totient 18480 : ℝ)⁻¹ by positivity)
    (fun j => norm_nonneg _) _ hcount
  intro j
  rw [norm_div, show ‖primeErrorZeroWeight d j‖ = (Nat.totient 18480 : ℝ)⁻¹ from
    norm_primeErrorOccurrenceWeight j.2.2]

/-- The count and coefficient bounds for the actual characters are discharged. -/
theorem primeError_eighth_of_character_formula (d : Nat.Primes)
    {C : ℝ} (hC : 0 ≤ C)
    (hzeros : ∀ j, (primeErrorZero d j).re ≤ 7/8)
    (V : ℝ → ℂ) (hline : ∀ᶠ x : ℝ in atTop, ‖V x‖ ≤ C * x ^ ((1 : ℝ)/16 - 1))
    (hformula : ∀ᶠ x : ℝ in atTop, (primeError (d : ℕ) 18480 x : ℂ) = V x +
      ∑' j, primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j - 1)) *
        (x : ℂ) ^ (primeErrorZero d j - 1)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, |primeError (d : ℕ) 18480 x| ≤ L * x ^ (-(1:ℝ)/8) :=
  primeError_eighth_of_shifted_formula (d : ℕ) 18480 (primeErrorZero d) (primeErrorZeroWeight d) V C hC
    hzeros (summable_primeError_zero_residue_norm d) hline hformula

/-- The critical-line consumer needs only its zero location and contour inputs. -/
theorem primeError_all_tolerances_of_character_line (d : Nat.Primes)
    (hzeros : ∀ j, (primeErrorZero d j).re ≤ 1/2)
    {C : ℝ} (hC : 0 ≤ C) (V : ℝ → ℂ)
    (hline : ∀ᶠ x : ℝ in atTop, ‖V x‖ ≤ C * x ^ ((1 : ℝ)/16 - 1))
    (hformula : ∀ᶠ x : ℝ in atTop, (primeError (d : ℕ) 18480 x : ℂ) = V x +
      ∑' j, primeErrorZeroWeight d j / (primeErrorZero d j * (primeErrorZero d j - 1)) *
        (x : ℂ) ^ (primeErrorZero d j - 1)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, |primeError (d : ℕ) 18480 x| ≤ x ^ (-(1:ℝ)/2 + η) :=
  primeError_all_tolerances_of_character_formula d hzeros (summable_primeError_zero_residue_norm d)
    hC V hline hformula η hη
end Zeta23Arithmetic.Research.Step4Compression.Continuation
