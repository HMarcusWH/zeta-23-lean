import Zeta23.ThmE.LandauChi
import Zeta23.Step4Compression.Analytic.Perron.FiniteStripGrowth
import Zeta23.Step4Compression.Analytic.Perron.EulerRampCorrection

/-! Bounds on the literal ramp for the actual uncompleted Dirichlet L-functions. -/
noncomputable section
open Real Complex Finset Set Filter MeasureTheory
open scoped Topology
namespace Zeta23.Step4Compression.Analytic.Perron

theorem zeta_logDeriv_gap_strip
    (free : ∀ z : ℂ, 7/8 < z.re → z ≠ 1 → riemannZeta z ≠ 0) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 6≤|s.im| → 43/48≤s.re → s.re≤2 →
      ‖logDeriv riemannZeta s‖ ≤ C*Real.log (|s.im|+3) := by
  obtain ⟨C,hC,pf⟩ := Zeta23.WeilEF.zeta_logDeriv_partial_fraction
  refine ⟨49*C,by positivity,fun s ht hlo hhi => ?_⟩
  simpa only [mul_assoc] using gap_log_derivative_le riemannZeta (logDeriv riemannZeta)
    (analyticOrderNatAt riemannZeta) (fun t => C*Real.log (|t|+3)) pf free s ht hlo hhi

private theorem nonprincipal_gap_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (free : ∀ z : ℂ, 7/8 < z.re → z ≠ 1 → χ.LFunction z ≠ 0) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 6≤|s.im| → 43/48≤s.re → s.re≤2 →
      ‖logDeriv χ.LFunction s‖ ≤ C*Real.log ((q:ℝ)*(|s.im|+3)) := by
  obtain ⟨C,hC,pf⟩ := Zeta23.ThmE.L_logDeriv_partial_fraction hχ
  refine ⟨49*C,by positivity,fun s ht hlo hhi => ?_⟩
  simpa only [mul_assoc] using gap_log_derivative_le χ.LFunction (logDeriv χ.LFunction)
    (analyticOrderNatAt χ.LFunction) (fun t => C*Real.log ((q:ℝ)*(|t|+3))) pf free s ht hlo hhi

/-- Uniform at all heights above six and all real parts from 43/48 to 2,
for principal, nonprincipal, primitive and imprimitive characters. -/
theorem character_logDeriv_gap_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (free : ∀ z : ℂ, 7/8 < z.re → z ≠ 1 → χ.LFunction z ≠ 0) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 6≤|s.im| → 43/48≤s.re → s.re≤2 →
      ‖logDeriv χ.LFunction s‖ ≤ C*Real.log ((q:ℝ)*(|s.im|+3)) := by
  by_cases hχ : χ=1
  · subst χ
    let E := fun s : ℂ => ∏ p ∈ q.primeFactors, eulerFactor p s
    let B : ℝ := ∑ p ∈ q.primeFactors, ‖Complex.log (p:ℂ)‖/(1-(p:ℝ)^(-(43/48:ℝ)))
    have eqL (z : ℂ) (hz : z≠1) : (1:DirichletCharacter ℂ q).LFunction z = E z*riemannZeta z :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hz
    have freeζ (z : ℂ) (hlo : 7/8<z.re) (hz : z≠1) : riemannZeta z≠0 := by
      intro h; exact free z hlo hz (by rw [eqL z hz,h,mul_zero])
    obtain ⟨C,hC,bound⟩ := zeta_logDeriv_gap_strip freeζ
    refine ⟨C+|B|, by positivity, fun s ht hlo hhi => ?_⟩
    have hs : s≠1 := by rintro rfl; norm_num at ht
    have hQ : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
    have hlog := one_le_log_abs_add_three ht
    have hlogQ : Real.log (|s.im|+3) ≤ Real.log ((q:ℝ)*(|s.im|+3)) :=
      Real.log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) hQ)
    obtain ⟨hE,hdE,hb⟩ := finite_euler_logDeriv_bound q.primeFactors
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt) (by norm_num : (0:ℝ)<43/48) hlo
    have hsum : logDeriv (1:DirichletCharacter ℂ q).LFunction s =
        logDeriv E s + logDeriv riemannZeta s := by
      have hev : (1:DirichletCharacter ℂ q).LFunction =ᶠ[𝓝 s] E*riemannZeta :=
        (eventually_ne_nhds hs).mono fun z hz => eqL z hz
      rw [(logDeriv_congr_nhds hev).eq_of_nhds,logDeriv_mul s hE (freeζ s (by linarith) hs) hdE (differentiableAt_riemannZeta hs)]
    rw [hsum]
    calc
      _ ≤ ‖logDeriv E s‖+‖logDeriv riemannZeta s‖ := norm_add_le _ _
      _ ≤ B + C*Real.log (|s.im|+3) := add_le_add hb (bound s ht hlo hhi)
      _ ≤ (C+|B|)*Real.log ((q:ℝ)*(|s.im|+3)) := by
        have ha := mul_le_mul_of_nonneg_left (hlog.trans hlogQ) (abs_nonneg B)
        nlinarith only [le_abs_self B,ha,mul_le_mul_of_nonneg_left hlogQ hC.le]
  · exact nonprincipal_gap_strip χ hχ free

/-- Under the family-003 zero strip, the actual uncompleted character's
absolutely convergent ramp on this line is O(x^(-5/48)). -/
theorem character_ramp_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (free : ∀ z : ℂ, 7/8 < z.re → z ≠ 1 → χ.LFunction z ≠ 0) :
    ∃ B : ℝ, 0≤B ∧ ∀ x : ℝ, 0<x → Integrable (rampIntegrand (logDeriv χ.LFunction) (43/48) x) ∧
      ‖∫ t : ℝ, rampIntegrand (logDeriv χ.LFunction) (43/48) x t‖ ≤ B*x^(-(5/48:ℝ)) := by
  obtain ⟨C,hC,bound⟩ := character_logDeriv_gap_strip χ free
  have hd : DifferentiableOn ℂ χ.LFunction ({1}ᶜ:Set ℂ) :=
    fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z (.inl hz)).differentiableWithinAt
  have hline := logDeriv_continuous_on_gap_line (fun z hz => hd.analyticOnNhd isOpen_compl_singleton z hz)
    free (by norm_num : (7/8:ℝ)<43/48) (by norm_num)
  have hQ : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have high (t : ℝ) (ht : 6≤|t|) : ‖logDeriv χ.LFunction (((43/48:ℝ):ℂ)+t*I)‖ ≤
      C*Real.log ((q:ℝ)*(|t|+3)) := by
    simpa using bound (((43/48:ℝ):ℂ)+t*I) (by simpa) (by simp) (by norm_num)
  simpa only [show (43/48:ℝ)-1= -(5/48:ℝ) by norm_num] using
    ramp_line_of_log_growth _ (by norm_num) (by norm_num) hQ hC.le hline high

end Zeta23.Step4Compression.Analytic.Perron
