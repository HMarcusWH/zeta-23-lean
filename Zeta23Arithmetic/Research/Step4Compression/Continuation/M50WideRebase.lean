import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26UniformRebase
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50WideRebaseData

/-! Additive wider source rebase. The retained exists_data theorem is attributed
Alpöge / Claude / Anthropic, upstream 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. The record update changes only logX₁ and the scale proof. -/

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The actual old upper endpoint, not just T², is admissible. -/
theorem m50_valid_rebase_wide (P : Parameters) (D : Data P) (hx : 0 < D.logX)
    (u : ℝ) (hu : u ∈ Icc (1e6*D.logX) D.logX₁) : ValidRebase D u := by
  obtain ⟨h₁,h₂,_,h₄,h₅⟩ := D.scale
  have hu0 : 0 < u := (mul_pos (by norm_num : (0:ℝ)<1e6) hx).trans_le hu.1
  exact ⟨h₁,h₂,hu.1,
    (mul_le_mul_of_nonneg_left hu.2 (by norm_num)).trans h₄,
    (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 hu.2) (by norm_num)).trans h₅⟩

theorem m50_wide_first_scale_exists (P : Parameters) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε<1/100) :
    ∀ᶠ x : ℝ in atTop, M50WideFirstScale P ε x := by
  filter_upwards [exists_data P (show 0<ε/6 by positivity) hε1,
    eventually_ge_atTop (2:ℝ)] with x hx hx2
  obtain ⟨D,hDx,hU,hwide,hlog,hthick⟩ := hx
  have hX : log x=D.logX := by rw [← hDx]; exact Real.log_exp _
  have hX0 : 0<D.logX := by
    rw [← hX]
    exact Real.log_pos (by linarith)
  have hell : 0<D.logB := Data.HasLogBound.pos D
  have hwide' : (1e6*D.logX)^2≤D.logX₁ := by
    simpa only [hX,Data.x₁,Real.log_exp] using hwide
  have hlog' : D.logB=x^ε := by
    rw [Real.rpow_def_of_pos (show 0<x by linarith)]
    have he : log D.logB=ε*log x := by simpa only [Data.b,Real.log_exp] using hlog
    rw [mul_comm (log x) ε,← he,Real.exp_log hell]
  have hthick' : (towerDeg D.s:ℝ)/D.logB≤#D.thick := by
    simpa only [Data.b,Real.log_exp] using hthick
  -- As in the source receiver, turn the actual thick-place lower bound
  -- into the logarithmic lower-size instance, then use its positivity.
  have := D.hasLogLower_of_le hthick'
  have ht : 0<(#D.thick:ℝ) := Data.HasLogBound.pos D
  have hA : (towerDeg D.s:ℝ)/#D.thick≤D.logB := by
    apply (div_le_iff₀ ht).mpr
    have h := (div_le_iff₀ hell).mp hthick'
    nlinarith only [h]
  have hEllT : D.logB≤exp (1e6*D.logX) := by
    rw [← Real.exp_log hell]
    apply Real.exp_le_exp.mpr
    linarith [D.scale.2.1,hX0]
  have hU' : D.logX₁ = x^(ε/6) := by simpa only [Data.x₁, Real.log_exp] using hU
  exact ⟨D,hDx,hlog',hU',hwide',hthick',ht,hA,hA.trans hEllT,
    fun u hu => m50_valid_rebase_wide P D hX0 u hu⟩

theorem m50_uniform_of_wide (P : Parameters) (ε x : ℝ)
    (h : M50WideFirstScale P ε x) : UniformFirstScale P ε x := by
  obtain ⟨D,hx,hb,hU,hsq,hthick,ht,hA,hAe,hwin⟩ := h
  exact ⟨D,hx,hb,hthick,ht,hAe,fun u hu => hwin u ⟨hu.1,hu.2.trans hsq⟩⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
