import Zeta23.Step4Compression.Native.ExactPrefixEnergy.ZeroDetector
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Integral Fourier Plancherel supplier

The mathematical proof bodies are extracted without modification from the
Plancherel and log-Fourier sections of
`Zeta23/OPICAFollowup/LogFourierSobolev.lean` at sealed commit
`96555f1f47974e1844dbc74b44d289c1f386f297`, blob
`2a111657aa7fbddea13a83c2a8d811884a389bac`, SHA256
`e83a452a615021238d912756f608ad346dd87187f70d0a177db6a2581e9afd9a`.
The parent module is not imported. This proof connects Mathlib's L2 Fourier
isometry to the actual integral Fourier transform for L1-intersection-L2
functions through equality of distributions. It retains the full real frequency
axis and explicitly changes from the 2*pi convention to the exp(-i*t*u)
convention, producing the factor 1/(2*pi).
-/

noncomputable section
open Set MeasureTheory Filter Complex
open scoped Topology Real FourierTransform SchwartzMap ContDiff

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy.FourierFoundation

section Plancherel

lemma integral_fourier_mul_eq_of_integrable' {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕 f x * g x = ∫ x, f x * 𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg

lemma continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

lemma L2_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  have h1 : (‖g‖ ^ 2 : ℂ) = inner ℂ g g := (inner_self_eq_norm_sq_to_K g).symm
  rw [MeasureTheory.L2.inner_def] at h1
  have h2 : (∫ a, inner ℂ (g a) (g a)) = ((∫ a, ‖g a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; funext a; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2] at h1
  exact_mod_cast h1

/-- Plancherel for the Mathlib Fourier transform on L¹ ∩ L²: the L² Fourier transform agrees with
the integral transform almost everywhere, and ∫ |𝓕 f|² = ∫ |f|². -/
theorem integral_norm_sq_fourier_of_mem {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) ∧ ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hf2.toLp f) with hF
  have hFc := continuous_fourier_of_integrable hf1
  have hpair : ∀ φ : 𝓢(ℝ, ℂ), ∫ x, φ x • F x = ∫ x, φ x • 𝓕 f x := by
    intro φ
    have h1 : ∫ x, φ x • F x = (F : 𝓢'(ℝ, ℂ)) φ := (Lp.toTemperedDistribution_apply F φ).symm
    rw [h1, hF, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    have h2 : ∫ x, (𝓕 φ) x • (hf2.toLp f) x = ∫ x, f x * 𝓕 (φ : ℝ → ℂ) x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, mul_comm, SchwartzMap.fourier_coe]
    rw [h2, ← integral_fourier_mul_eq_of_integrable' hf1 φ.integrable]
    congr 1; funext x; rw [smul_eq_mul, mul_comm]
  have hae : (F : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp F).locallyIntegrable (by norm_num))
      hFc.locallyIntegrable (fun g hg hgs => ?_)
    have hgc : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    have hgd : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have := hpair (hgc.toSchwartzMap hgd)
    calc ∫ x, g x • F x = ∫ x, (hgc.toSchwartzMap hgd) x • F x := by
          congr 1
      _ = ∫ x, (hgc.toSchwartzMap hgd) x • 𝓕 f x := this
      _ = ∫ x, g x • 𝓕 f x := by
          congr 1
  have hint : Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) := by
    have := (memLp_two_iff_integrable_sq_norm (Lp.memLp F).1).mp (Lp.memLp F)
    exact this.congr (hae.mono (fun x hx => by simp only [hx]))
  refine ⟨hint, ?_⟩
  have e1 : ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral]
    exact integral_congr_ae (hae.mono (fun x hx => by simp only [hx]))
  have e2 : ∫ t, ‖f t‖ ^ 2 = ‖hf2.toLp f‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral]
    exact integral_congr_ae (hf2.coeFn_toLp.mono (fun x hx => by simp only [hx]))
  rw [e1, e2, hF, Lp.norm_fourier_eq]

end Plancherel

section LogFourier

/-- The logarithmic Fourier transform 𝓕_log f(ξ) = ∫ f(t) e^(-iξt) dt (no 2π in the phase;
Plancherel factor 1/(2π)). -/
def logFourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ t, cexp (-((ξ * t : ℝ) : ℂ) * I) * f t

/-- Conversion to the pinned Mathlib convention 𝓕 f(w) = ∫ e^(-2πi t w) f(t) dt. -/
theorem logFourier_eq_fourier (f : ℝ → ℂ) (ξ : ℝ) : logFourier f ξ = 𝓕 f (ξ / (2 * π)) := by
  rw [Real.fourier_real_eq, logFourier]
  congr 1; funext t
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 1
  congr 1
  push_cast
  field_simp

/-- Plancherel with factor 1/(2π) for f ∈ L¹ ∩ L². -/
theorem logFourier_plancherel {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Integrable (fun ξ => ‖logFourier f ξ‖ ^ 2) ∧
      ∫ t, ‖f t‖ ^ 2 = 1 / (2 * π) * ∫ ξ, ‖logFourier f ξ‖ ^ 2 := by
  obtain ⟨hI, hE⟩ := integral_norm_sq_fourier_of_mem hf1 hf2
  have hfun : (fun ξ => ‖logFourier f ξ‖ ^ 2) = fun ξ => (fun η => ‖𝓕 f η‖ ^ 2) (ξ / (2 * π)) := by
    funext ξ; rw [logFourier_eq_fourier]
  refine ⟨by rw [hfun]; exact hI.comp_div (by positivity), ?_⟩
  rw [hfun, Measure.integral_comp_div (fun η => ‖𝓕 f η‖ ^ 2) (2 * π), hE, smul_eq_mul,
    abs_of_pos (by positivity)]
  field_simp

end LogFourier

end Zeta23.Step4Compression.Native.ExactPrefixEnergy.FourierFoundation
