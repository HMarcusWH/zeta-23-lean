import Zeta23.Step4Compression.Analytic.Perron.ReflectedCharacterLine
import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorRampLines

/-! The 1/16 integral in the explicit formula for the actual prime error. -/
noncomputable section
open Real Complex Filter Set Finset MeasureTheory DirichletCharacter
open scoped Topology
open Zeta23.Step4Compression.Analytic.Perron Zeta23.RHReference
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The arithmetic line integral has size O(x^(-15/16)), including all
finite Euler factors and the principal term. -/
theorem primeErrorPerron_sixteenth_line (hNV : SevenEighthsNonvanishing)
    (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d%8=7) (hc : M.Coprime d) :
    ∃ B : ℝ, 0≤B ∧ ∀ x : ℝ, 0<x →
      Integrable (fun t : ℝ => primeErrorPerronIntegrand d M x (((1/16:ℝ):ℂ)+t*I)) ∧
      ‖∫ t : ℝ, primeErrorPerronIntegrand d M x (((1/16:ℝ):ℂ)+t*I)‖ ≤ B*x^(-(15/16:ℝ)) := by
  classical
  have H {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
    character_sixteenth_line (fun χ z h hz => hNV χ h (fun H => hz H.2)) χ
  have hne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
      (hs : s.re=1/16) : χ.LFunction s≠0 := by
    obtain ⟨_,_,h⟩ := H χ
    exact (h s hs).1
  have hstrip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
      ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 6≤|s.im| → 1/16 ≤ s.re → s.re≤1/16 →
        ‖logDeriv χ.LFunction s‖ ≤ C*Real.log (1*(|s.im|+3)) := by
    obtain ⟨C,hC,h⟩ := H χ
    exact ⟨C,hC,fun s ht hl hh => by simpa only [one_mul] using (h s (le_antisymm hh hl)).2 ht⟩
  let z (t : ℝ) : ℂ := ((1/16:ℝ):ℂ)+t*I
  have hr (t : ℝ) : (z t).re=1/16 := by simp [z]
  have hi (t : ℝ) : (z t).im=t := by simp [z]
  have hs1 (t : ℝ) : z t≠1 := by intro hh; have h := hr t; rw [hh] at h; norm_num at h
  have Hχ (t : ℝ) := primeErrorPerronSeries_eq_character_average_of_nonzero d M hd hc (hs1 t)
    (fun χ => hne χ _ (hr t))
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hcont {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Continuous (fun t => logDeriv χ.LFunction (z t)) := by
    have D : DifferentiableOn ℂ χ.LFunction ({1}ᶜ:Set ℂ) :=
      fun w hw => (differentiableAt_LFunction χ w (.inl hw)).differentiableWithinAt
    rw [continuous_iff_continuousAt]
    intro t
    have A := D.analyticOnNhd isOpen_compl_singleton (z t) (hs1 t)
    have h : ContinuousAt (logDeriv χ.LFunction) (z t) :=
      A.deriv.continuousAt.div A.continuousAt (hne χ _ (hr t))
    exact h.tendsto.comp (show Tendsto z (𝓝 t) (𝓝 (z t)) from hz.continuousAt)
  have he : Continuous (fun t => primeErrorPerronSeries d M (z t)) := by
    simp_rw [Hχ]
    exact (continuous_finsetSum _ (fun ξ _ => (hcont (quadTwist ξ d)).sub (hcont ξ))).div_const _
  obtain ⟨C,hC,bb⟩ := finite_strip_growth_on (fun ξ : DirichletCharacter ℂ M => logDeriv (quadTwist ξ d).LFunction)
    (fun ξ : DirichletCharacter ℂ M => logDeriv ξ.LFunction) 1 1 le_rfl le_rfl (M.totient:ℂ)
    (fun ξ => hstrip (quadTwist ξ d)) (fun ξ => hstrip ξ)
  have high (t : ℝ) (ht : 6≤|t|) : ‖primeErrorPerronSeries d M (z t)‖ ≤ C*Real.log (1*(|t|+3)) := by
    rw [Hχ t,one_mul]
    simpa only [hi] using bb (z t) (by rwa [hi]) (hr t).ge (hr t).le
  have eqr (x t : ℝ) : primeErrorPerronIntegrand d M x (z t) = rampIntegrand (primeErrorPerronSeries d M) (1/16) x t := by
    unfold primeErrorPerronIntegrand rampIntegrand perronRampTransform z
    ring
  change ∃ B : ℝ, 0≤B ∧ ∀ x : ℝ, 0<x →
    Integrable (fun t : ℝ => primeErrorPerronIntegrand d M x (z t)) ∧
      ‖∫ t : ℝ, primeErrorPerronIntegrand d M x (z t)‖ ≤ B*x^(-(15/16:ℝ))
  simp_rw [eqr]
  simpa only [show (1/16:ℝ)-1 = -(15/16:ℝ) by norm_num] using
    ramp_line_of_log_growth _ (by norm_num) (by norm_num) (by norm_num) hC he high

end Zeta23Arithmetic.Research.Step4Compression.Continuation
