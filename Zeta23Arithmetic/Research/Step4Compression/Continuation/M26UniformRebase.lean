/-
Source rebase and admissible-data existence are retained from Alpöge / Claude /
Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. No old prime-error upper or old star proof value is invoked.
Uncompiled candidate source. All actual arithmetic supply remains explicit.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M26RebaseDefinitions

noncomputable section
open Real Set Filter Finset Parameters
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Rebase every u in the original window, before the signed selector. -/
theorem m26_valid_rebase_window (P : Parameters) (D : Data P)
    (hx : 0<D.logX) (hwide : (1e6*D.logX)^2≤D.logX₁)
    (u : ℝ) (hu : u∈Icc (1e6*D.logX) ((1e6*D.logX)^2)) :
    ValidRebase D u := by
  obtain ⟨h₁,h₂,_,h₄,h₅⟩ := D.scale
  have hu0 : 0<u := (mul_pos (by norm_num : (0:ℝ)<1e6) hx).trans_le hu.1
  have hu₁ : u≤D.logX₁ := hu.2.trans hwide
  exact ⟨h₁,h₂,hu.1,
    (mul_le_mul_of_nonneg_left hu₁ (by norm_num)).trans h₄,
    (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 hu₁) (by norm_num)).trans h₅⟩

/-- Retained exists_data gives the first-scale witness. No receipt is
selected after a favorable u has been seen. -/
theorem m26_first_scale_exists (P : Parameters) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε<1/100) :
    ∀ᶠ x : ℝ in atTop, UniformFirstScale P ε x := by
  filter_upwards [exists_data P (show 0<ε/6 by positivity) hε1,
    eventually_ge_atTop (2:ℝ)] with x hx hx2
  obtain ⟨D,hDx,_,hwide,hlog,hthick⟩ := hx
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
  exact ⟨D,hDx,hlog',hthick',ht,hA.trans hEllT,
    fun u hu=>m26_valid_rebase_window P D hX0 hwide' u hu⟩

/-- An actual universal FullAggregateSupplier supplies every admissible
rebased Data at σ=0. This does not use a remainder or RH as its premise. -/
theorem m26_relaxed_at_scale_of_full (P : Parameters) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε<1/100) (full : FullAggregateSupplier) :
    ∀ᶠ x : ℝ in atTop, RelaxedAtScale P ε 0 x := by
  filter_upwards [m26_first_scale_exists P ε hε hε1] with x hx
  obtain ⟨D,hDx,hlog,hthick,ht,hA,hwindow⟩ := hx
  refine ⟨D,hDx,hlog,hthick,ht,hA,?_⟩
  intro u hu
  let hv := hwindow u hu
  refine ⟨hv,?_⟩
  let D' := rebase D u hv
  obtain ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hs,hfull,hbudget⟩ := full P D'
  exact ⟨n,k,y,V,δ,J,Q,g,hn,hk,hi,hI,hs,hfull,by simpa using hbudget⟩

/-- Strict exponent slack, with ε chosen once for each requested η. -/
theorem m26_relaxed_power_of_full (full : FullAggregateSupplier) :
    independent_slack_or_balanced_supplier_relaxed_power_target := by
  intro P _ _ η hη
  let ε : ℝ := min (η/12) (1/200)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε1 : ε<1/100 := by
    dsimp [ε]
    linarith [min_le_right (η/12) (1/200:ℝ)]
  have hgap : 6*ε+0<η := by
    dsimp [ε]
    linarith [min_le_left (η/12) (1/200:ℝ)]
  exact ⟨ε,0,hε,hε1,le_rfl,hgap,m26_relaxed_at_scale_of_full P ε hε hε1 full⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
