import Zeta23.OPICATerminal.Analytic.Weighted.WeightedPoleData

open Complex Filter MeasureTheory Set Topology
open scoped Classical

noncomputable section

namespace Zeta23.OPICATerminal.Weighted

private theorem punctured_ne (p : ℂ) : ∀ᶠ w in 𝓝[≠] p, w ≠ p := self_mem_nhdsWithin

-- The residue is preserved even when the pole is nonreal.
example (p : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h p ∧
      ∀ᶠ w in 𝓝[≠] p, (1 : ℂ) / (w - p) = 1 / (w - p) + h w := by
  refine local_simple_pole_expansion
    (analyticAt_const.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [punctured_ne p] with w hw
  field_simp [sub_ne_zero.mpr hw]

-- Equal and opposite principal parts give the zero-residue branch.
example (p : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h p ∧
      ∀ᶠ w in 𝓝[≠] p, (1 : ℂ) / (w - p) - 1 / (w - p) = h w := by
  let F : ℂ → ℂ := fun w => 1 / (w - p) - 1 / (w - p)
  have hF : F = fun _ => 0 := by funext w; simp [F]
  have hM : MeromorphicAt F p := hF.symm ▸ analyticAt_const.meromorphicAt
  have hr : Tendsto (fun w => (w - p) * F w) (𝓝[≠] p) (𝓝 0) := by
    simpa only [hF, mul_zero] using tendsto_const_nhds
  simpa only [F, zero_div, zero_add] using local_simple_pole_expansion hM hr

-- An arbitrary value at the removable point is corrected by normal form.
example (p : ℂ) :
    let F := Function.update (fun _ : ℂ => (1 : ℂ)) p 0
    F p = 0 ∧ ¬ AnalyticAt ℂ F p ∧ toMeromorphicNFAt F p p = 1 := by
  classical
  let F := Function.update (fun _ : ℂ => (1 : ℂ)) p 0
  change F p = 0 ∧ ¬ AnalyticAt ℂ F p ∧ toMeromorphicNFAt F p p = 1
  have hValue : F p = 0 := Function.update_self p 0 _
  have hPunctured : F =ᶠ[𝓝[≠] p] fun _ => (1 : ℂ) := by
    filter_upwards [punctured_ne p] with w hw
    exact Function.update_of_ne hw ..
  refine ⟨hValue, ?_, ?_⟩
  · intro hA
    have h₀ : Tendsto F (𝓝[≠] p) (𝓝 0) := by
      have hLim : Tendsto F (𝓝[≠] p) (𝓝 (F p)) :=
        hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [hValue] using hLim
    have h₁ : Tendsto F (𝓝[≠] p) (𝓝 1) := tendsto_const_nhds.congr' hPunctured.symm
    exact zero_ne_one (tendsto_nhds_unique h₀ h₁)
  · have hEq := toMeromorphicNFAt_eventuallyEq_nhds_congr hPunctured
    exact hEq.eq_of_nhds.trans (congrFun (toMeromorphicNFAt_eq_self.mpr
      analyticAt_const.meromorphicNFAt) p)

-- Merely multiplying a second-order pole by the linear factor cannot
-- produce a finite residue limit.
example (p r : ℂ) :
    ¬ Tendsto (fun w => (w - p) * (1 : ℂ) / (w - p) ^ 2) (𝓝[≠] p) (𝓝 r) := by
  intro h
  have hFactor : Tendsto (fun w : ℂ => w - p) (𝓝[≠] p) (𝓝 0) := by
    have hC : ContinuousAt (fun w : ℂ => w - p) p :=
      continuousAt_id.sub continuousAt_const
    have hLim : Tendsto (fun w : ℂ => w - p) (𝓝[≠] p) (𝓝 (p - p)) :=
      hC.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using hLim
  have h₀ : Tendsto (fun w => (w - p) * ((w - p) * (1 : ℂ) / (w - p) ^ 2))
      (𝓝[≠] p) (𝓝 0) := by simpa only [zero_mul] using hFactor.mul h
  have h₁ : Tendsto (fun w => (w - p) * ((w - p) * (1 : ℂ) / (w - p) ^ 2))
      (𝓝[≠] p) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [punctured_ne p] with w hw
    field_simp [sub_ne_zero.mpr hw] <;> ring
  exact zero_ne_one (tendsto_nhds_unique h₀ h₁)

example (r : ℂ → ℂ) : (-(1 : ℂ)) ∉ shiftedPoleSet r 2 := by
  norm_num [shiftedPoleSet]

example : (1 : ℂ) ∈ shiftedPoleSet (fun _ => 1) 2 := by
  simp [shiftedPoleSet]

example : ¬ ∀ x : ℝ, 0 < x → (-(1 : ℂ)) ≠ 0 →
    0 < (-(1 : ℂ)).re ∧ (-(1 : ℂ)).im = 0 := by
  intro h
  have hneg := (h 1 (by norm_num) (by norm_num)).1
  norm_num at hneg

-- Test the adapter's pointwise normalization and Laplace equation at a
-- nonreal point of the initial convergence domain, including the b=0 case.
example : ∃ F : ℂ → ℂ,
    Deduction.PoleData (fun _ => 0) F (shiftedPoleSet (fun _ => 0) 0) ∧
      F (3 + I) = 0 := by
  have hP : IsPolar (fun _ => 0) (fun _ => 0) := by
    refine ⟨measurable_const, 0, fun _ => 0, fun _ => analyticAt_const.meromorphicAt,
      ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simpa only [mul_zero] using analyticOnNhd_const
    · simp
  obtain ⟨F, hF⟩ := shifted_poleData_of_isPolar hP (b := 0) (by norm_num) (by simp)
  have hData : Deduction.PoleData (fun _ => 0) F (shiftedPoleSet (fun _ => 0) 0) := by
    simpa only [mul_zero] using hF
  exact ⟨F, hData, by simpa using hData.laplace (3 + I) (by norm_num [Complex.add_re])⟩

example (d : Nat.Primes) : weightedResidue d 1 = 0 :=
  weightedResidue_eq_zero_of_one_le_re d (by simp)

end Zeta23.OPICATerminal.Weighted
