module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A zero-free half-plane turns a local partial fraction expansion into a
uniform upper-strip bound. The numerical gap is 43/48 − 7/8 = 1/48. -/
public section
noncomputable section
open Real Complex Set Finset MeasureTheory
namespace Zeta23.Step4Compression.Analytic.Perron

/-- All imaginary heights on the strip are covered. No choice of a
subsequence of heights occurs in this estimate. -/
theorem gap_log_derivative_le (f D : ℂ → ℂ) (m : ℂ → ℕ) (A : ℝ → ℝ)
    (pf : ∀ t : ℝ, 6 ≤ |t| → ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) | f ρ = 0}) ∧
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ A t ∧
      ∀ s ∈ Metric.closedBall (2 + t*I) (3/2), f s ≠ 0 →
        ‖D s - ∑ ρ ∈ Z, (m ρ : ℂ)/(s-ρ)‖ ≤ A t)
    (free : ∀ z : ℂ, 7/8 < z.re → z ≠ 1 → f z ≠ 0)
    (s : ℂ) (ht : 6 ≤ |s.im|) (hlo : 43/48 ≤ s.re) (hhi : s.re ≤ 2) :
    ‖D s‖ ≤ 49 * A s.im := by
  obtain ⟨Z,hZ,hm,hpf⟩ := pf s.im ht
  have hs : s ∈ Metric.closedBall (2 + s.im * I) (3/2) := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have h : s - (2+s.im*I) = ((s.re-2:ℝ):ℂ) := by apply Complex.ext <;> simp
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]; linarith
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at ht
  have hsum : ‖∑ ρ ∈ Z, (m ρ:ℂ)/(s-ρ)‖ ≤ 48*A s.im := by
    calc
      _ ≤ ∑ ρ ∈ Z, ‖(m ρ:ℂ)/(s-ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, 48*(m ρ:ℝ) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hmem : ρ ∈ (Z:Set ℂ) := hρ
        rw [hZ] at hmem
        obtain ⟨hball,hzero⟩ := hmem
        have hρ1 : ρ ≠ 1 := by
          rintro rfl
          rw [Metric.mem_closedBall,dist_eq_norm] at hball
          have him := Complex.abs_im_le_norm (1-(2+s.im*I))
          rw [show (1-(2+s.im*I)).im = -s.im by simp, abs_neg] at him
          linarith
        have hr : ρ.re ≤ 7/8 := le_of_not_gt fun h => free ρ h hρ1 hzero
        have hgap : (1:ℝ)/48 ≤ ‖s-ρ‖ := by
          have hrn := Complex.abs_re_le_norm (s-ρ)
          have he := le_abs_self (s.re-ρ.re)
          rw [sub_re] at hrn; linarith
        rw [norm_div,Complex.norm_natCast]
        apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hgap)).mpr
        have hn : (0:ℝ) ≤ m ρ := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right hgap hn]
      _ ≤ 48*A s.im := by rw [← Finset.mul_sum]; linarith
  have h := hpf s hs (free s (by linarith) hs1)
  calc
    ‖D s‖ = ‖(D s - ∑ ρ ∈ Z, (m ρ:ℂ)/(s-ρ)) + ∑ ρ ∈ Z, (m ρ:ℂ)/(s-ρ)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le ..).trans (by linarith only [h,hsum])

/-- Integrability of the literal twice-divided Perron kernel on a vertical
line from the logarithmic large-height estimate and continuity at finite height. -/
theorem integrable_ramp_line {D : ℝ → ℂ} {σ Q C : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hQ : 1 ≤ Q) (hC : 0 ≤ C) (hD : Continuous D)
    (bound : ∀ t : ℝ, 6 ≤ |t| → ‖D t‖ ≤ C*Real.log (Q*(|t|+3))) :
    Integrable (fun t : ℝ => D t / (((σ:ℂ)+t*I)*((σ:ℂ)+t*I-1))) := by
  let s (t : ℝ) : ℂ := σ+t*I
  let g (t : ℝ) := D t/(s t*(s t-1))
  have hs : Continuous s := by unfold s; fun_prop
  have hn (t : ℝ) : s t*(s t-1) ≠ 0 := by
    apply mul_ne_zero
    · intro h; have := congrArg Complex.re h; simp [s] at this; linarith
    · intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hg : Continuous g := hD.div (hs.mul (hs.sub continuous_const)) hn
  let K := 2*C*(Real.log (2*Q)+2)
  have maj : Integrable (fun t : ℝ => K*((1:ℝ)+‖t‖^2)^(-(3/2:ℝ)/2)) :=
    (integrable_rpow_neg_one_add_norm_sq (E:=ℝ) (μ:=volume) (by rw [Module.finrank_self]; norm_num)).const_mul K
  change Integrable g
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-6:ℝ) 6),integrableOn_union]
  refine ⟨hg.continuousOn.integrableOn_compact isCompact_Icc, maj.integrableOn.mono' hg.aestronglyMeasurable.restrict ?_⟩
  apply ae_restrict_of_forall_mem (MeasurableSet.compl measurableSet_Icc)
  intro t ht
  have ht6 : 6 ≤ |t| := by
    by_contra! h
    exact ht ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
  let B := 1+t^2
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B^(1/4:ℝ) := Real.one_le_rpow (by dsimp [B]; nlinarith [sq_nonneg t]) (by norm_num)
  have ht0 : 0 < |t| := by linarith
  have hQ0 : 0 < Q := by linarith
  have hlogQ : 0 ≤ Real.log (2*Q) := Real.log_nonneg (by linarith)
  have hquarter : |t|^(1/2:ℝ) ≤ B^(1/4:ℝ) := by
    have rhs : |t|^(1/2:ℝ) = (|t|^2)^(1/4:ℝ) := by
      rw [← Real.rpow_natCast_mul ht0.le]; norm_num
    rw [rhs,sq_abs]
    exact Real.rpow_le_rpow (sq_nonneg _) (by dsimp [B]; linarith) (by norm_num)
  have hlog : Real.log (Q*(|t|+3)) ≤ (Real.log (2*Q)+2)*B^(1/4:ℝ) := by
    calc
      _ ≤ Real.log ((2*Q)*|t|) := Real.log_le_log (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left ht6 hQ0.le,hQ0])
      _ = Real.log (2*Q) + Real.log |t| := Real.log_mul (ne_of_gt (show 0 < 2*Q by positivity)) ht0.ne'
      _ ≤ _ := by
        have h := Real.log_le_rpow_div ht0.le (by norm_num : (0:ℝ)<1/2)
        nlinarith only [h,hquarter,mul_le_mul_of_nonneg_left hB1 hlogQ]
  have him : |t| ≤ ‖s t‖ := by simpa [s] using Complex.abs_im_le_norm (s t)
  have him1 : |t| ≤ ‖s t-1‖ := by simpa [s] using Complex.abs_im_le_norm (s t-1)
  have hden : B ≤ 2*(‖s t‖*‖s t-1‖) := by
    have h := mul_le_mul him him1 ht0.le (norm_nonneg _)
    have h1 := mul_le_mul ht6 ht6 (by norm_num) ht0.le
    dsimp [B]; nlinarith only [h,h1,sq_abs t]
  have hden' : 0 < ‖s t‖*‖s t-1‖ := by linarith
  have he : B^(-(3/2:ℝ)/2) = B^(1/4:ℝ)/B := by
    rw [show -(3/2:ℝ)/2=1/4-1 by norm_num,Real.rpow_sub hB,Real.rpow_one]
  rw [Real.norm_eq_abs,sq_abs]
  change ‖g t‖ ≤ K*B^(-(3/2:ℝ)/2)
  dsimp only [g]
  rw [he,← mul_div_assoc,norm_div,norm_mul,div_le_div_iff₀ hden' hB]
  have h' := (bound t ht6).trans (mul_le_mul_of_nonneg_left hlog hC)
  have hn' : 0 ≤ C*((Real.log (2*Q)+2)*B^(1/4:ℝ)) := by positivity
  dsimp [K]
  nlinarith only [mul_le_mul_of_nonneg_right h' hB.le, mul_le_mul_of_nonneg_left hden hn']

/-- The factor on the literal vertical line has norm exactly x^(σ−1).
The absolute mass of the divided log derivative is the implied constant. -/
theorem ramp_integral_norm_le (σ : ℝ) {g : ℝ → ℂ} (hg : Integrable g) (x : ℝ) (hx : 0<x) :
    Integrable (fun t : ℝ => (x:ℂ)^((σ:ℂ)+t*I-1)*g t) ∧
    ‖∫ t : ℝ, (x:ℂ)^((σ:ℂ)+t*I-1)*g t‖ ≤ (∫ t : ℝ, ‖g t‖)*x^(σ-1) := by
  have hn (t : ℝ) : ‖(x:ℂ)^((σ:ℂ)+t*I-1)*g t‖ = x^(σ-1)*‖g t‖ := by
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
  have hxc : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have cont : Continuous (fun t : ℝ => (x:ℂ)^((σ:ℂ)+t*I-1)) := by fun_prop (disch := assumption)
  refine ⟨(hg.norm.const_mul (x^(σ-1))).mono' (cont.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => (hn t).le), ?_⟩
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ = _ := by simp_rw [hn]; rw [integral_const_mul,mul_comm]

/-- The literal ramp after parametrizing the vertical line by its imaginary part. -/
@[expose] def rampIntegrand (D : ℂ → ℂ) (σ x t : ℝ) : ℂ :=
  (x:ℂ)^((σ:ℂ)+t*I-1) * (D ((σ:ℂ)+t*I) / (((σ:ℂ)+t*I)*((σ:ℂ)+t*I-1)))

/-- The implied constant is uniform in the positive scale x. -/
theorem ramp_line_of_log_growth (D : ℂ → ℂ) {σ Q C : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hQ : 1 ≤ Q) (hC : 0 ≤ C) (hD : Continuous (fun t : ℝ => D ((σ:ℂ)+t*I)))
    (bound : ∀ t : ℝ, 6 ≤ |t| → ‖D ((σ:ℂ)+t*I)‖ ≤ C*Real.log (Q*(|t|+3))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 < x → Integrable (rampIntegrand D σ x) ∧
      ‖∫ t : ℝ, rampIntegrand D σ x t‖ ≤ B*x^(σ-1) := by
  let g (t : ℝ) := D ((σ:ℂ)+t*I) / (((σ:ℂ)+t*I)*((σ:ℂ)+t*I-1))
  have hg : Integrable g := integrable_ramp_line hσ hσ1 hQ hC hD bound
  exact ⟨∫ t : ℝ, ‖g t‖, integral_nonneg (fun _ => norm_nonneg _), fun x hx =>
    ramp_integral_norm_le σ hg x hx⟩

end Zeta23.Step4Compression.Analytic.Perron
