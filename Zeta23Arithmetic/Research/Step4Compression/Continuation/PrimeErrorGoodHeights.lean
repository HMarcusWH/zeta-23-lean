import Zeta23.Step4Compression.Analytic.Perron.SimultaneousHeights
import Zeta23.Step4Compression.Analytic.Perron.CharacterSelectedHorizontals
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorSixteenthLine
import Zeta23Arithmetic.Research.Step4Compression.Continuation.CharacterZeroBandCount
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorPerronZeros

/-! A common sequence of rectangles for the entire arithmetic character sum. -/
noncomputable section
open Real Complex Filter Set Finset MeasureTheory DirichletCharacter
open scoped Topology Interval
open Zeta23.Step4Compression.Analytic.Perron Zeta23.RHReference
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

private theorem entireL_zero_off_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s≠1) : entireL χ s=0 ↔ χ.LFunction s=0 := by
  by_cases h : χ=1
  · subst χ; simp [entireL,LFunctionTrivChar₁,Function.update_of_ne hs,sub_ne_zero.mpr hs]
  · simp [entireL,h]

private theorem occurrence_at_site (d : Nat.Primes) {s : ℂ} (h0 : 0<s.re) (h1 : s.re<1)
    (hs : primeErrorZeroSite d s) : ∃ j : PrimeErrorZeroOccurrence d, primeErrorZero d j=s := by
  obtain ⟨χ,h|h⟩ := hs
  · have hn := not_iff_not.mpr (tendsto_sub_mul_logDeriv_entireL (s:=s) χ).1
    have hh : 0 < analyticOrderNatAt (entireL χ) s := Nat.pos_of_ne_zero (hn.mpr (not_ne_iff.mpr h))
    exact ⟨⟨⟨s,h0,h1⟩,χ,Sum.inl ⟨0,hh⟩⟩,rfl⟩
  · have hn := not_iff_not.mpr (tendsto_sub_mul_logDeriv_entireL (s:=s) (quadTwist χ (d:ℕ))).1
    have hh : 0 < analyticOrderNatAt (entireL (quadTwist χ (d:ℕ))) s := Nat.pos_of_ne_zero (hn.mpr (not_ne_iff.mpr h))
    exact ⟨⟨⟨s,h0,h1⟩,χ,Sum.inr ⟨0,hh⟩⟩,rfl⟩

/-- The selected heights are shared by all characters, both horizontal signs
and all real scales x≥1. -/
theorem primeErrorPerron_good_heights (hNV : SevenEighthsNonvanishing)
    (d : Nat.Primes) (hd : (d:ℕ)%8=7) (hc : Nat.Coprime 18480 (d:ℕ)) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ (∀ n,0<T n) ∧
      (∀ n, ∀ s ∈ RectangleBorder (((1/16:ℝ):ℂ)-(T n:ℂ)*I) ((2:ℂ)+(T n:ℂ)*I), ¬primeErrorZeroSite d s) ∧
      ∀ x : ℝ, 1≤x →
        Tendsto (fun n => HIntegral (primeErrorPerronIntegrand (d:ℕ) 18480 x) (1/16) 2 (-T n)) atTop (𝓝 0) ∧
        Tendsto (fun n => HIntegral (primeErrorPerronIntegrand (d:ℕ) 18480 x) (1/16) 2 (T n)) atTop (𝓝 0) := by
  classical
  obtain ⟨K,hK,count⟩ := primeError_occurrence_band_card_le_log d
  let (n : ℕ) : Fintype {j : PrimeErrorZeroOccurrence d // ⌊|(primeErrorZero d j).im|⌋₊=n} := primeErrorBandFintype d n
  obtain ⟨B,hB,T,hlim,far⟩ := simultaneous_heights_of_count (primeErrorZero d) hK count Zeta23.WeilEF.exists_far_point
  have ht (n : ℕ) : 6≤T n := by linarith [(far n).1,Nat.cast_nonneg (α:=ℝ) n]
  have hp (n : ℕ) : 0<T n := by linarith [ht n]
  have hfar (n : ℕ) (s : ℂ) (h0 : 0<s.re) (h1 : s.re<1) (hz : primeErrorZeroSite d s) :
      1/(B*Real.sqrt (T n)) ≤ |T n-abs s.im| := by
    obtain ⟨j,rfl⟩ := occurrence_at_site d h0 h1 hz
    exact (far n).2.2 j
  have hb (ξ : DirichletCharacter ℂ 18480) := character_selected_horizontals ξ hB T ht
    (fun n z h0 h1 hz => hfar n z h0 h1 ⟨ξ,Or.inl ((entireL_zero_off_one ξ (by rintro rfl; norm_num at h1)).mpr hz)⟩)
  have hw (ξ : DirichletCharacter ℂ 18480) := character_selected_horizontals (quadTwist ξ (d:ℕ)) hB T ht
    (fun n z h0 h1 hz => hfar n z h0 h1 ⟨ξ,Or.inr ((entireL_zero_off_one _ (by rintro rfl; norm_num at h1)).mpr hz)⟩)
  choose A hA f using hb
  choose D hD g using hw
  have h16 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : s.re=1/16) : entireL χ s≠0 := by
    obtain ⟨_,_,h⟩ := character_sixteenth_line (fun χ z h hz => hNV χ h (fun H => hz H.2)) χ
    exact fun hh => (h s hs).1 ((entireL_zero_off_one χ (by intro e; rw [e] at hs; norm_num at hs)).mp hh)
  have hborder (n : ℕ) (s : ℂ) (hs : s∈RectangleBorder (((1/16:ℝ):ℂ)-(T n:ℂ)*I) ((2:ℂ)+(T n:ℂ)*I)) :
      ¬primeErrorZeroSite d s := by
    rintro ⟨ξ,hz⟩
    have hinside := rectangleBorder_subset_rectangle _ _ hs
    have hr : 1/16 ≤ s.re ∧ s.re≤2 := by
      have hh := (Complex.mem_reProdIm.mp hinside).1
      have he : s.re ∈ Set.uIcc (1/16:ℝ) 2 := by simpa using hh
      rw [Set.uIcc_of_le (by norm_num : (1/16:ℝ)≤2)] at he
      exact he
    have hdich : s.re=1/16 ∨ s.re=2 ∨ |s.im|=T n := by
      have hedge : s.im= -T n ∨ s.re=1/16 ∨ s.im=T n ∨ s.re=2 := by
        simp only [RectangleBorder,Set.mem_union,Complex.mem_reProdIm,Set.mem_singleton_iff] at hs
        simp at hs ⊢
        tauto
      rcases hedge with h|h|h|h
      · exact Or.inr (Or.inr (by rw [h,abs_neg,abs_of_pos (hp n)]))
      · exact Or.inl h
      · exact Or.inr (Or.inr (by rw [h,abs_of_pos (hp n)]))
      · exact Or.inr (Or.inl h)
    rcases hdich with h|h|h
    · exact hz.elim (h16 ξ s h) (h16 _ s h)
    · exact hz.elim (entireL_ne_zero ξ (s:=s) (by linarith)) (entireL_ne_zero _ (s:=s) (by linarith))
    · have hne : s≠1 := by rintro rfl; simp at h; linarith [hp n]
      exact hz.elim (fun h' => (f ξ n s h hr.1 hr.2).1 ((entireL_zero_off_one _ hne).mp h'))
        (fun h' => (g ξ n s h hr.1 hr.2).1 ((entireL_zero_off_one _ hne).mp h'))
  let L : ℝ := (∑ ξ, (D ξ+A ξ))/‖(Nat.totient 18480:ℂ)‖
  have hL : 0≤L := div_nonneg (Finset.sum_nonneg fun ξ _ => add_nonneg (hD ξ).le (hA ξ).le) (norm_nonneg _)
  have bound (n : ℕ) (s : ℂ) (him : |s.im|=T n) (hl : 1/16 ≤ s.re) (hh : s.re≤2) :
      ‖primeErrorPerronSeries (d:ℕ) 18480 s‖ ≤ L*T n := by
    have hne : s≠1 := by rintro rfl; simp at him; linarith [hp n]
    rw [primeErrorPerronSeries_eq_character_average_of_terms (d:ℕ) 18480 hd hc hne
      (fun ξ => ⟨(f ξ n s him hl hh).1,(g ξ n s him hl hh).1⟩),norm_div]
    unfold L
    rw [div_mul_eq_mul_div,Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro ξ _
    apply (norm_sub_le _ _).trans
    linarith only [(f ξ n s him hl hh).2,(g ξ n s him hl hh).2]
  refine ⟨T,hlim,hp,hborder,fun x hx => ?_⟩
  have eqr (u y : ℝ) : primeErrorPerronIntegrand (d:ℕ) 18480 x ((u:ℂ)+y*I) =
      rampIntegrand (primeErrorPerronSeries (d:ℕ) 18480) u x y := by
    unfold primeErrorPerronIntegrand rampIntegrand perronRampTransform
    ring
  have edge {ε : ℝ} (he : |ε|=1) := selected_ramp_horizontals _ (by norm_num : (1/16:ℝ)≤2)
    le_rfl hL T hlim hp bound hx he
  constructor
  · simpa only [HIntegral,eqr,neg_one_mul] using edge (ε:= -1) (by norm_num)
  · simpa only [HIntegral,eqr,one_mul] using edge (ε:= 1) (by norm_num)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
