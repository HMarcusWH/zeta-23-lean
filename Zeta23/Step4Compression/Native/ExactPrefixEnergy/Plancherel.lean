import Zeta23.Step4Compression.Native.ExactPrefixEnergy.FourierPlancherel

/-!
# Complete critical-line Plancherel identity

The logarithmic residual is the actual source on the positive log half-line,
with its literal exp(-u/2) factor. L1 and L2 membership are established before
the integral Fourier transform is used. Both the entire real frequency axis and
the normalization 1/(2*pi) are retained.
-/

noncomputable section

open Set MeasureTheory Filter Complex
open scoped Topology

namespace Zeta23.Step4Compression.Native.ExactPrefixEnergy

open FourierFoundation

def logResidual (J : ℕ) (o e : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun u =>
    ((Real.exp (-u / 2) * residual J o e (Real.exp u) : ℝ) : ℂ))

theorem measurable_logResidual (J : ℕ) (o e : ℝ) : Measurable (logResidual J o e) := by
  unfold logResidual
  apply Measurable.indicator _ measurableSet_Ioi
  fun_prop

theorem logResidual_integrable (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) : Integrable (logResidual J o e) := by
  unfold logResidual
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  have hExp : IntegrableOn (fun u : ℝ => Real.exp (-u / 2)) (Ioi 0) := by
    convert integrableOn_exp_mul_Ioi (a := (-1 / 2 : ℝ)) (by norm_num) 0 using 1
    congr 1
    ext u
    congr 1
    ring
  have hm : Measurable (fun u : ℝ =>
      ((Real.exp (-u / 2) * residual J o e (Real.exp u) : ℝ) : ℂ)) := by fun_prop
  refine (hExp.const_mul (residualBound J o e)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [] with u
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (residual_abs_le_bound J o e hJ heven (Real.exp u)) (Real.exp_pos (-u / 2)).le

theorem logResidual_norm_sq (J : ℕ) (o e u : ℝ) :
    ‖logResidual J o e u‖ ^ 2 = (Ioi (0 : ℝ)).indicator
      (fun t => Real.exp t * (residual J o e (Real.exp t) ^ 2 / Real.exp t ^ 2)) u := by
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · rw [logResidual, indicator_of_mem hu, indicator_of_mem hu,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    have hExp : Real.exp (-u / 2) ^ 2 = (Real.exp u)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    rw [hExp]
    field_simp
  · simp [logResidual, hu]

theorem logResidual_sq_integrable (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    Integrable (fun u : ℝ => ‖logResidual J o e u‖ ^ 2) := by
  simp_rw [logResidual_norm_sq]
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  have hi := (integrableOn_comp_exp_Ioi
    (fun x : ℝ => residual J o e x ^ 2 / x ^ 2) 0).mpr
      (by simpa only [Real.exp_zero] using energy_integrable J o e hJ heven)
  simpa only [smul_eq_mul] using hi

theorem logResidual_memLp_two (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) : MemLp (logResidual J o e) 2 :=
  (memLp_two_iff_integrable_sq_norm (measurable_logResidual J o e).aestronglyMeasurable).mpr
    (logResidual_sq_integrable J o e hJ heven)

theorem logResidual_integral_norm_sq (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    (∫ u : ℝ, ‖logResidual J o e u‖ ^ 2) = energy J o e := by
  simp_rw [logResidual_norm_sq]
  rw [integral_indicator measurableSet_Ioi]
  have heq := integral_comp_exp_Ioi (fun x : ℝ => residual J o e x ^ 2 / x ^ 2) 0
  rw [Real.exp_zero] at heq
  simpa only [smul_eq_mul] using heq.trans (energy_eq_complete_integral J o e hJ heven).symm

theorem ofReal_exp_cpow (u : ℝ) (s : ℂ) :
    ((Real.exp u : ℝ) : ℂ) ^ s = Complex.exp ((u : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]

theorem logResidual_fourier_kernel (J : ℕ) (o e t u : ℝ) :
    Complex.exp (-((t * u : ℝ) : ℂ) * I) *
        ((Real.exp (-u / 2) * residual J o e (Real.exp u) : ℝ) : ℂ) =
      Real.exp u • ((residual J o e (Real.exp u) : ℂ) *
        ((Real.exp u : ℝ) : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) - 1)) := by
  have hkernel : Complex.exp (-((t * u : ℝ) : ℂ) * I) * (Real.exp (-u / 2) : ℂ) =
      (Real.exp u : ℂ) *
        ((Real.exp u : ℝ) : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) - 1) := by
    rw [ofReal_exp_cpow, Complex.ofReal_exp, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [Complex.ofReal_mul, Complex.real_smul] at hkernel ⊢
  linear_combination hkernel * (residual J o e (Real.exp u) : ℂ)

theorem logResidual_logFourier_eq_mellin (J : ℕ) (o e t : ℝ) :
    logFourier (logResidual J o e) t =
      residualMellin J o e ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  unfold logFourier logResidual
  have hpoint : (fun u : ℝ => Complex.exp (-((t * u : ℝ) : ℂ) * I) *
      (Ioi (0 : ℝ)).indicator (fun v =>
        ((Real.exp (-v / 2) * residual J o e (Real.exp v) : ℝ) : ℂ)) u) =
      (Ioi (0 : ℝ)).indicator (fun u => Complex.exp (-((t * u : ℝ) : ℂ) * I) *
        ((Real.exp (-u / 2) * residual J o e (Real.exp u) : ℝ) : ℂ)) := by
    funext u
    by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [hu]
  rw [hpoint, integral_indicator measurableSet_Ioi]
  simp_rw [logResidual_fourier_kernel]
  have heq := integral_comp_exp_Ioi (fun x : ℝ =>
    (residual J o e x : ℂ) * (x : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I) - 1)) 0
  simpa only [Real.exp_zero, residualMellin] using heq

theorem critical_line_norm_sq (t : ℝ) :
    ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ^ 2 = (1 / 4 : ℝ) + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  <;> ring

theorem logResidual_logFourier_norm_sq (J : ℕ) (o e t : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    ‖logFourier (logResidual J o e) t‖ ^ 2 =
      ‖1 - riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) *
        sourceDirichlet J o e ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((1 / 4 : ℝ) + t ^ 2) := by
  have hs : 0 < ((1 / 2 : ℂ) + (t : ℂ) * I).re := by norm_num
  have hs1 : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  rw [logResidual_logFourier_eq_mellin,
    residual_mellin_eq J o e hJ heven _ hs hs1, norm_div, div_pow,
    critical_line_norm_sq]

theorem mellin_plancherel_integrable (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    Integrable (fun t : ℝ =>
      ‖1 - riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) *
        sourceDirichlet J o e ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((1 / 4 : ℝ) + t ^ 2)) := by
  have h := (logFourier_plancherel (logResidual_integrable J o e hJ heven)
    (logResidual_memLp_two J o e hJ heven)).1
  simpa only [logResidual_logFourier_norm_sq J o e _ hJ heven] using h

/-- A07: full critical-line Plancherel, with the exact no-2*pi phase normalization. -/
theorem energy_eq_mellin_plancherel (J : ℕ) (o e : ℝ)
    (hJ : 0 < J) (heven : Even J) :
    energy J o e = 1 / (2 * Real.pi) * ∫ t : ℝ,
      ‖1 - riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) *
        sourceDirichlet J o e ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
        ((1 / 4 : ℝ) + t ^ 2) := by
  have h := (logFourier_plancherel (logResidual_integrable J o e hJ heven)
    (logResidual_memLp_two J o e hJ heven)).2
  simpa only [logResidual_integral_norm_sq J o e hJ heven,
    logResidual_logFourier_norm_sq J o e _ hJ heven] using h

end Zeta23.Step4Compression.Native.ExactPrefixEnergy
