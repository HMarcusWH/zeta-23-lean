module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Uniform control on the Euler factors removed from the principal character. -/
public section
noncomputable section
open Real Complex Finset Set Filter
namespace Zeta23.Step4Compression.Analytic.Perron

@[expose] def twistedEulerFactor (v : ℂ) (p : ℕ) (s : ℂ) : ℂ := 1-v*(p:ℂ)^(-s)

@[expose] def eulerFactor (p : ℕ) (s : ℂ) : ℂ := 1-(p:ℂ)^(-s)

theorem twistedEulerFactor_one (p : ℕ) : twistedEulerFactor 1 p = eulerFactor p := by
  funext z; simp [twistedEulerFactor,eulerFactor]

theorem twistedEulerFactor_hasDerivAt (v : ℂ) {p : ℕ} (hp : 1<p) (s : ℂ) :
    HasDerivAt (twistedEulerFactor v p) (v*((p:ℂ)^(-s)*Complex.log (p:ℂ))) s := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p≠0 by omega)
  change HasDerivAt (fun z : ℂ => 1-v*(p:ℂ)^(-z)) _ s
  simpa using
    ((((hasDerivAt_id s).neg.const_cpow (c:=(p:ℂ)) (.inl hp0)).const_mul v).const_sub 1)

theorem eulerFactor_hasDerivAt {p : ℕ} (hp : 1<p) (s : ℂ) :
    HasDerivAt (eulerFactor p) ((p:ℂ)^(-s)*Complex.log (p:ℂ)) s := by
  simpa only [twistedEulerFactor_one,one_mul] using twistedEulerFactor_hasDerivAt 1 hp s

theorem twistedEulerFactor_logDeriv_bound {v : ℂ} (hv : ‖v‖≤1) {p : ℕ}
    (hp : 1<p) {σ : ℝ} (hσ : 0<σ) {s : ℂ} (hs : σ≤s.re) :
    twistedEulerFactor v p s ≠ 0 ∧ ‖logDeriv (twistedEulerFactor v p) s‖ ≤
      ‖Complex.log (p:ℂ)‖/(1-(p:ℝ)^(-σ)) := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have hpR0 : (0:ℝ) < p := by linarith
  have hmag : ‖v*(p:ℂ)^(-s)‖ ≤ (p:ℝ)^(-σ) := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hv).trans
    change ‖((p:ℝ):ℂ)^(-s)‖ ≤ _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpR0,Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hpR.le (neg_le_neg hs)
  have hsmall := Real.rpow_lt_one_of_one_lt_of_neg hpR (neg_lt_zero.mpr hσ)
  have hden : 1-(p:ℝ)^(-σ) ≤ ‖twistedEulerFactor v p s‖ := by
    calc 1-(p:ℝ)^(-σ) ≤ 1-‖v*(p:ℂ)^(-s)‖ := by linarith
      _ ≤ _ := by simpa [twistedEulerFactor] using norm_sub_norm_le (1:ℂ) (v*(p:ℂ)^(-s))
  have hpos : 0<‖twistedEulerFactor v p s‖ := by linarith
  refine ⟨norm_pos_iff.mp hpos,?_⟩
  rw [logDeriv_apply,(twistedEulerFactor_hasDerivAt v hp s).deriv,← mul_assoc,norm_div,norm_mul]
  apply div_le_div₀ (norm_nonneg _) _ (by linarith) hden
  simpa using mul_le_mul_of_nonneg_right (hmag.trans hsmall.le) (norm_nonneg (Complex.log (p:ℂ)))

theorem eulerFactor_logDeriv_bound {p : ℕ} (hp : 1<p) {σ : ℝ} (hσ : 0<σ)
    {s : ℂ} (hs : σ≤s.re) :
    eulerFactor p s ≠ 0 ∧ ‖logDeriv (eulerFactor p) s‖ ≤
      ‖Complex.log (p:ℂ)‖/(1-(p:ℝ)^(-σ)) := by
  simpa only [twistedEulerFactor_one,one_mul] using
    twistedEulerFactor_logDeriv_bound (v:=1) (by simp) hp hσ hs

/-- All Euler factors introduced in induction to a higher modulus have an
explicit total bound, independent of the height. -/
theorem finite_twisted_euler_logDeriv_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 1 < p)
    (v : ℕ → ℂ) (hv : ∀ p ∈ P, ‖v p‖≤1) {σ : ℝ} (hσ : 0<σ) {s : ℂ} (hs : σ≤s.re) :
    let E := fun z : ℂ => ∏ p ∈ P, twistedEulerFactor (v p) p z
    E s ≠ 0 ∧ DifferentiableAt ℂ E s ∧ ‖logDeriv E s‖ ≤
      ∑ p ∈ P, ‖Complex.log (p:ℂ)‖/(1-(p:ℝ)^(-σ)) := by
  dsimp only
  have hne (p) (hp : p∈P) := (twistedEulerFactor_logDeriv_bound (hv p hp) (hP p hp) hσ hs).1
  have hd (p) (hp : p∈P) := (twistedEulerFactor_hasDerivAt (v p) (hP p hp) s).differentiableAt
  refine ⟨Finset.prod_ne_zero_iff.mpr hne, DifferentiableAt.fun_finsetProd hd, ?_⟩
  rw [logDeriv_fun_prod hne hd]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
    (twistedEulerFactor_logDeriv_bound (hv p hp) (hP p hp) hσ hs).2)

/-- The principal character is the special case v(p)=1. -/
theorem finite_euler_logDeriv_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 1 < p)
    {σ : ℝ} (hσ : 0<σ) {s : ℂ} (hs : σ≤s.re) :
    let E := fun z : ℂ => ∏ p ∈ P, eulerFactor p z
    E s ≠ 0 ∧ DifferentiableAt ℂ E s ∧ ‖logDeriv E s‖ ≤
      ∑ p ∈ P, ‖Complex.log (p:ℂ)‖/(1-(p:ℝ)^(-σ)) := by
  simpa only [twistedEulerFactor_one,one_mul] using
    finite_twisted_euler_logDeriv_bound P hP (fun _ => 1) (by simp) hσ hs

/-- Continuity of the actual logarithmic derivative on the chosen vertical line. -/
theorem logDeriv_continuous_on_gap_line {f : ℂ → ℂ}
    (han : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ f z)
    (free : ∀ z : ℂ, 7/8 < z.re → z ≠ 1 → f z ≠ 0)
    {σ : ℝ} (hlo : 7/8 < σ) (hhi : σ < 1) :
    Continuous (fun t : ℝ => logDeriv f ((σ:ℂ)+t*I)) := by
  have hline : Continuous (fun t : ℝ => (σ:ℂ)+t*I) := by fun_prop
  rw [continuous_iff_continuousAt]
  intro t
  let z : ℂ := σ+t*I
  have hz : z.re=σ := by simp [z]
  have hz1 : z≠1 := by intro h; rw [h] at hz; simp at hz; linarith
  have ha := han z hz1
  have hcont : ContinuousAt (logDeriv f) z := ha.deriv.continuousAt.div ha.continuousAt (free z (by rwa [hz]) hz1)
  exact hcont.tendsto.comp (show Tendsto (fun u : ℝ => (σ:ℂ)+u*I) (nhds t) (nhds z) from hline.continuousAt)

end Zeta23.Step4Compression.Analytic.Perron
