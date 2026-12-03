import Zeta23.Step4Compression.Native.S5.Targets

noncomputable section
open Set MeasureTheory Real
open scoped BigOperators
namespace Zeta23.Step4Compression.Native.S5

theorem background_zero (j : ℕ) : background j (fun _=>0) := by
  refine ⟨0,0,by simp,by simp,?_⟩
  simp

theorem background_add {j : ℕ} {B C : ℝ→ℝ}
    (hB : background j B) (hC : background j C) :
    background j (fun t=>B t+C t) := by
  obtain ⟨p,q,hp,hq,hB⟩ := hB
  obtain ⟨p',q',hp',hq',hC⟩ := hC
  refine ⟨p+p',q+q',(Polynomial.natDegree_add_le _ _).trans (max_le hp hp'),
    (Polynomial.natDegree_add_le _ _).trans (max_le hq hq'),?_⟩
  intro t
  change B t+C t = _
  rw [hB,hC,Polynomial.eval_add,Polynomial.eval_add]
  ring

theorem background_neg {j : ℕ} {B : ℝ→ℝ} (hB : background j B) :
    background j (fun t=>-B t) := by
  obtain ⟨p,q,hp,hq,hB⟩ := hB
  refine ⟨-p,-q,by simpa using hp,by simpa using hq,?_⟩
  intro t
  change -B t = _
  rw [hB,Polynomial.eval_neg,Polynomial.eval_neg]
  ring

theorem background_sub {j : ℕ} {B C : ℝ→ℝ}
    (hB : background j B) (hC : background j C) :
    background j (fun t=>B t-C t) := by
  simpa only [sub_eq_add_neg] using background_add hB (background_neg hC)

theorem background_continuous {j : ℕ} {B : ℝ→ℝ} (hB : background j B) :
    Continuous B := by
  obtain ⟨p,q,_,_,h⟩ := hB
  have he : B=(fun t=>exp (t/2)*p.eval t+exp (-t/2)*q.eval t) := funext h
  rw [he]
  fun_prop

def quotientCosts (j : ℕ) (X : ℝ) (f : ℝ→ℝ) : Set ℝ :=
  {r | ∃ B : ℝ→ℝ, background j B ∧
    r=∫ t in Icc (log (firstScale X)) (log X), |f t-B t|}

theorem quotientCosts_nonempty (j : ℕ) (X : ℝ) (f : ℝ→ℝ) :
    (quotientCosts j X f).Nonempty :=
  ⟨_,fun _=>0,background_zero j,rfl⟩

theorem quotientCosts_bddBelow (j : ℕ) (X : ℝ) (f : ℝ→ℝ) :
    BddBelow (quotientCosts j X f) := by
  refine ⟨0,?_⟩
  rintro r ⟨B,hB,rfl⟩
  exact integral_nonneg (fun _=>abs_nonneg _)

/-- Infimum, not minimizer: the approximation holds even without an attained
best exponential-polynomial fit. Finite integrability is a separate premise
in the metric/transport theorem; the real cost set itself is nonnegative. -/
theorem quotient_l1_nonneg_and_approx (j : ℕ) (X : ℝ) (f : ℝ→ℝ) :
    0 ≤ quotientL1 j X f ∧
    (∀ B : ℝ→ℝ, background j B →
      quotientL1 j X f ≤ ∫ t in Icc (log (firstScale X)) (log X), |f t-B t|) ∧
    ∀ ε>0, ∃ B : ℝ→ℝ, background j B ∧
      (∫ t in Icc (log (firstScale X)) (log X), |f t-B t|)<quotientL1 j X f+ε := by
  change 0 ≤ sInf (quotientCosts j X f) ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · apply le_csInf (quotientCosts_nonempty j X f)
    rintro r ⟨B,hB,rfl⟩
    exact integral_nonneg (fun _=>abs_nonneg _)
  · intro B hB
    exact csInf_le (quotientCosts_bddBelow j X f) ⟨B,hB,rfl⟩
  · intro ε hε
    obtain ⟨r,⟨B,hB,rfl⟩,hr⟩ :=
      exists_lt_of_csInf_lt (quotientCosts_nonempty j X f)
        (show sInf (quotientCosts j X f)<sInf (quotientCosts j X f)+ε by linarith)
    exact ⟨B,hB,hr⟩

/-- Two-sided quotient stability, with the finite L1 hypotheses visible.
The cost of the same background is transported in both directions. -/
theorem quotient_l1_lipschitz_mod_background (j : ℕ) (X : ℝ)
    (f g B₀ e : ℝ→ℝ)
    (hf : IntegrableOn f (Icc (log (firstScale X)) (log X)))
    (hg : IntegrableOn g (Icc (log (firstScale X)) (log X)))
    (he : IntegrableOn e (Icc (log (firstScale X)) (log X)))
    (hB₀ : background j B₀) (hfg : ∀ t,f t=g t+B₀ t+e t) :
    |quotientL1 j X f-quotientL1 j X g| ≤
      ∫ t in Icc (log (firstScale X)) (log X), |e t| := by
  let I := Icc (log (firstScale X)) (log X)
  let E := ∫ t in I, |e t|
  have hBg (B : ℝ→ℝ) (hB : background j B) : IntegrableOn B I :=
    (background_continuous hB).continuousOn.integrableOn_compact isCompact_Icc
  have forward : quotientL1 j X f ≤ quotientL1 j X g+E := by
    by_contra hn
    let ε := (quotientL1 j X f-quotientL1 j X g-E)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨B,hB,hcost⟩ := (quotient_l1_nonneg_and_approx j X g).2.2 ε hε
    have hFB := (quotient_l1_nonneg_and_approx j X f).2.1 _
      (background_add hB hB₀)
    have hmono : (∫ t in I, |f t-(B t+B₀ t)|) ≤
        (∫ t in I, |g t-B t|)+E := by
      dsimp [E]
      have hsum : (∫ t in I, (|g t-B t|+|e t|)) =
          (∫ t in I, |g t-B t|)+(∫ t in I, |e t|) :=
        integral_add (hg.sub (hBg B hB)).abs he.abs
      rw [← hsum]
      apply setIntegral_mono_on
      · exact (hf.sub ((hBg B hB).add (hBg B₀ hB₀))).abs
      · exact ((hg.sub (hBg B hB)).abs).add he.abs
      · exact measurableSet_Icc
      · intro t ht
        rw [hfg]
        convert abs_add_le (g t-B t) (e t) using 1
        congr 1; ring
    dsimp [I] at hmono
    dsimp [ε] at hcost
    have hfail : quotientL1 j X g+E < quotientL1 j X f := lt_of_not_ge hn
    linarith only [hFB,hmono,hcost,hfail]
  have backward : quotientL1 j X g ≤ quotientL1 j X f+E := by
    by_contra hn
    let ε := (quotientL1 j X g-quotientL1 j X f-E)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨B,hB,hcost⟩ := (quotient_l1_nonneg_and_approx j X f).2.2 ε hε
    have hGB := (quotient_l1_nonneg_and_approx j X g).2.1 _ (background_sub hB hB₀)
    have hmono : (∫ t in I, |g t-(B t-B₀ t)|) ≤
        (∫ t in I, |f t-B t|)+E := by
      dsimp [E]
      have hsum : (∫ t in I, (|f t-B t|+|e t|)) =
          (∫ t in I, |f t-B t|)+(∫ t in I, |e t|) :=
        integral_add (hf.sub (hBg B hB)).abs he.abs
      rw [← hsum]
      apply setIntegral_mono_on
      · exact (hg.sub ((hBg B hB).sub (hBg B₀ hB₀))).abs
      · exact ((hf.sub (hBg B hB)).abs).add he.abs
      · exact measurableSet_Icc
      · intro t ht
        have hpoint : g t - (B t - B₀ t) = (f t - B t) + (-e t) := by
          rw [hfg t]
          ring
        rw [hpoint]
        simpa only [abs_neg] using abs_add_le (f t - B t) (-e t)
    dsimp [I] at hmono
    dsimp [ε] at hcost
    have hfail : quotientL1 j X f+E < quotientL1 j X g := lt_of_not_ge hn
    linarith only [hGB,hmono,hcost,hfail]
  exact abs_le.mpr ⟨by linarith only [backward],by linarith only [forward]⟩

end Zeta23.Step4Compression.Native.S5
