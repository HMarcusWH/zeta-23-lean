import Zeta23.Step4Compression.Analytic.Perron.CharacterRampLine
import Zeta23.Step4Compression.Analytic.Perron.FiniteStripGrowth
import Zeta23.Step4Compression.Analytic.Perron.RampHorizontals
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorRightLine
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimitiveCharacterOrders

/-! The vertical and horizontal estimates for the actual centered prime error
follow from the family-003 nonvanishing statement at this mathlib revision. -/
noncomputable section
open Real Complex Filter Set Finset MeasureTheory DirichletCharacter
open scoped Topology
open Zeta23.Step4Compression.Analytic.Perron Zeta23.RHReference
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

private theorem logDeriv_entireL_off_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s≠1) (hne : χ.LFunction s≠0) :
    logDeriv (entireL χ) s = (if χ=1 then 1/(s-1) else 0)+logDeriv χ.LFunction s := by
  by_cases hc : χ=1
  · subst χ
    simp only [entireL,ite_true,logDeriv_apply,deriv_LFunctionTrivChar₁_apply_of_ne_one q hs,
      LFunctionTrivChar₁,Function.update_of_ne hs]
    change ((s-1)*deriv (1:DirichletCharacter ℂ q).LFunction s+(1:DirichletCharacter ℂ q).LFunction s) /
        ((s-1)*(1:DirichletCharacter ℂ q).LFunction s) = _
    field_simp [sub_ne_zero.mpr hs,hne]; ring
  · simp [entireL,hc]

/-- At every regular point in the zero-free half-plane, the principal
subtraction cancels the pole of the regularized character, including M=1. -/
theorem primeErrorPerronSeries_eq_character_average_of_terms
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d%8=7) (hc : M.Coprime d)
    {s : ℂ} (hs : s≠1)
    (H : ∀ ξ : DirichletCharacter ℂ M, ξ.LFunction s≠0 ∧ (quadTwist ξ d).LFunction s≠0) :
    primeErrorPerronSeries d M s =
      (∑ ξ : DirichletCharacter ℂ M, (logDeriv (quadTwist ξ d).LFunction s-logDeriv ξ.LFunction s)) /
        (M.totient:ℂ) := by
  classical
  have term (ξ : DirichletCharacter ℂ M) :
      logDeriv (entireL (quadTwist ξ d)) s - logDeriv (entireL ξ) s =
        (logDeriv (quadTwist ξ d).LFunction s-logDeriv ξ.LFunction s) -
          (if ξ=1 then 1/(s-1) else 0) := by
    rw [logDeriv_entireL_off_one _ hs (H ξ).2,logDeriv_entireL_off_one _ hs (H ξ).1,
      ite_eq_right (quadTwist_ne_one ξ d (by omega) hc)]
    ring
  unfold primeErrorPerronSeries logDerivMean
  simp_rw [term]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem primeErrorPerronSeries_eq_character_average_of_nonzero
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d%8=7) (hc : M.Coprime d)
    {s : ℂ} (hs : s≠1)
    (H : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.LFunction s≠0) :
    primeErrorPerronSeries d M s =
      (∑ ξ : DirichletCharacter ℂ M, (logDeriv (quadTwist ξ d).LFunction s-logDeriv ξ.LFunction s)) /
        (M.totient:ℂ) :=
  primeErrorPerronSeries_eq_character_average_of_terms d M hd hc hs (fun ξ => ⟨H ξ,H _⟩)

/-- Above the seven-eighths line the family theorem supplies the local
nonvanishing needed for this identity. -/
theorem primeErrorPerronSeries_eq_character_average (hNV : SevenEighthsNonvanishing)
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d%8=7) (hc : M.Coprime d)
    {s : ℂ} (hlo : (7/8:ℝ)<s.re) (hs : s≠1) :
    primeErrorPerronSeries d M s =
      (∑ ξ : DirichletCharacter ℂ M, (logDeriv (quadTwist ξ d).LFunction s-logDeriv ξ.LFunction s)) /
        (M.totient:ℂ) :=
  primeErrorPerronSeries_eq_character_average_of_nonzero d M hd hc hs
    (fun χ => hNV χ hlo (fun h => hs h.2))

/-- All four edges use the same fixed conductor estimate. -/
theorem primeErrorPerronSeries_gap_strip (hNV : SevenEighthsNonvanishing)
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d%8=7) (hc : M.Coprime d) :
    ∃ C : ℝ, 0≤C ∧ ∀ s : ℂ, 6≤|s.im| → 43/48 ≤ s.re → s.re≤2 →
      ‖primeErrorPerronSeries d M s‖ ≤ C*Real.log (|s.im|+3) := by
  let f (ξ : DirichletCharacter ℂ M) := logDeriv (quadTwist ξ d).LFunction
  let g (ξ : DirichletCharacter ℂ M) := logDeriv ξ.LFunction
  have H {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) := character_logDeriv_gap_strip χ
    (fun z hz hne => hNV χ hz (fun h => hne h.2))
  obtain ⟨C,hC,bound⟩ := finite_strip_growth f g ((M*d:ℕ):ℝ) (M:ℝ)
    (by exact_mod_cast NeZero.pos (M*d)) (by exact_mod_cast NeZero.pos M) (M.totient:ℂ)
    (fun ξ => H (quadTwist ξ d)) (fun ξ => H ξ)
  refine ⟨C,hC,fun s ht hlo hhi => ?_⟩
  have hne : s≠1 := by rintro rfl; norm_num at ht
  rw [primeErrorPerronSeries_eq_character_average hNV d M hd hc (by linarith) hne]
  exact bound s ht hlo hhi

private theorem primeError_integrand_eq_ramp (d M : ℕ) [Fact d.Prime] [NeZero M]
    (x σ t : ℝ) :
    primeErrorPerronIntegrand d M x ((σ:ℂ)+t*I) = rampIntegrand (primeErrorPerronSeries d M) σ x t := by
  unfold primeErrorPerronIntegrand rampIntegrand perronRampTransform
  ring

/-- Exact vertical integrability and a constant independent of x for the
shifted line contribution. -/
theorem primeErrorPerron_left_line (hNV : SevenEighthsNonvanishing)
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d%8=7) (hc : M.Coprime d) :
    ∃ B : ℝ, 0≤B ∧ ∀ x : ℝ, 0<x →
      Integrable (fun t : ℝ => primeErrorPerronIntegrand d M x (((43/48:ℝ):ℂ)+t*I)) ∧
      ‖∫ t : ℝ, primeErrorPerronIntegrand d M x (((43/48:ℝ):ℂ)+t*I)‖ ≤ B*x^(-(5/48:ℝ)) := by
  classical
  obtain ⟨C,hC,bound⟩ := primeErrorPerronSeries_gap_strip hNV d M hd hc
  let z (t : ℝ) : ℂ := ((43/48:ℝ):ℂ)+t*I
  have hre (t : ℝ) : (z t).re=(43/48:ℝ) := by simp [z]
  have him (t : ℝ) : (z t).im=t := by simp [z]
  have hne (t : ℝ) : z t≠1 := by intro h; have hh := hre t; rw [h] at hh; norm_num at hh
  have hchar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Continuous (fun t : ℝ => logDeriv χ.LFunction (z t)) := by
    have ha : DifferentiableOn ℂ χ.LFunction ({1}ᶜ:Set ℂ) :=
      fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w (.inl hw)).differentiableWithinAt
    exact logDeriv_continuous_on_gap_line (fun w hw => ha.analyticOnNhd isOpen_compl_singleton w hw)
      (fun w h hw => hNV χ h (fun H => hw H.2)) (by norm_num) (by norm_num)
  have he (t : ℝ) := primeErrorPerronSeries_eq_character_average hNV d M hd hc (s:=z t) (by rw [hre]; norm_num) (hne t)
  have hs : Continuous (fun t : ℝ => primeErrorPerronSeries d M (z t)) := by
    simp_rw [he]
    exact (continuous_finsetSum _ (fun ξ _ => (hchar (quadTwist ξ d)).sub (hchar ξ))).div_const _
  have high (t : ℝ) (ht : 6≤|t|) : ‖primeErrorPerronSeries d M (z t)‖ ≤ C*Real.log (1*(|t|+3)) := by
    simpa only [him,one_mul] using bound (z t) (by rwa [him]) (by rw [hre]) (by rw [hre]; norm_num)
  simp_rw [primeError_integrand_eq_ramp]
  simpa only [show (43/48:ℝ)-1 = -(5/48:ℝ) by norm_num] using
    ramp_line_of_log_growth _ (by norm_num) (by norm_num) (by norm_num) hC hs high

/-- Top and bottom of the actual centered Perron rectangle converge to
zero through all real heights. Take ε = 1 or ε = −1. -/
theorem primeErrorPerron_horizontal (hNV : SevenEighthsNonvanishing)
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d%8=7) (hc : M.Coprime d)
    {x ε : ℝ} (hx : 1≤x) (hε : |ε|=1) :
    Tendsto (fun T : ℝ => ∫ u in (43/48:ℝ)..2, primeErrorPerronIntegrand d M x ((u:ℂ)+((ε*T:ℝ):ℂ)*I)) atTop (𝓝 0) := by
  obtain ⟨C,hC,bound⟩ := primeErrorPerronSeries_gap_strip hNV d M hd hc
  simp_rw [primeError_integrand_eq_ramp]
  exact ramp_horizontal_tendsto_zero _ (by norm_num) le_rfl hC (le_rfl (a:=(1:ℝ)))
    (fun s ht hlo hhi => by simpa only [one_mul] using bound s ht hlo hhi) hx hε

end Zeta23Arithmetic.Research.Step4Compression.Continuation
