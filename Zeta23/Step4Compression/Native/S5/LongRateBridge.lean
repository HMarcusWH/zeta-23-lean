import Zeta23.Step4Compression.Native.S5.PrimitiveRates
import Zeta23.Step4Compression.Native.S5.LongMobiusRate

noncomputable section
open Real Filter
open scoped Topology
open Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5

/-- Exact long-rate receiver for a proved subpower quotient error on
the actual standard cutoff. This is not a proof of the Type I error. -/
theorem long_mobius_quotient_exact_rate_of_subpower_error
    (j : ℕ) (E : ℝ→ℝ) (hj : 1≤j)
    (h : ∀ᶠ X in atTop,0≤E X ∧ |localQuotient j X-longStandard j X|≤E X)
    (hE : Tendsto (fun X=>log (1+E X)/log X) atTop (𝓝 0)) :
    Tendsto (fun X=>log (1+longStandard j X)/log X) atTop
      (𝓝 Zeta23.OPICATerminal.displacement) := by
  let D (T : ℝ) := localQuotient j (exp T)
  let L (T : ℝ) := longStandard j (exp T)
  let F (T : ℝ) := E (exp T)
  have hD : Tendsto (logRate D) atTop (𝓝 Zeta23.OPICATerminal.displacement) := by
    change Tendsto (fun T => log (1 + D T) / T) atTop _
    simpa only [D, Function.comp_def, Real.log_exp] using
      (local_quotient_exact_rate j hj).comp Real.tendsto_exp_atTop
  have hF : Tendsto (logRate F) atTop (𝓝 0) := by
    change Tendsto (fun T => log (1 + F T) / T) atTop _
    simpa only [F, Function.comp_def, Real.log_exp] using
      hE.comp Real.tendsto_exp_atTop
  have hh : ∀ᶠ T : ℝ in atTop,0≤D T ∧ 0≤L T ∧ 0≤F T ∧ |D T-L T|≤F T := by
    filter_upwards [Real.tendsto_exp_atTop.eventually h] with T ht
    exact ⟨(quotient_l1_nonneg_and_approx j (exp T) _).1,
      (quotient_l1_nonneg_and_approx j (exp T) _).1,ht.1,ht.2⟩
  have hL := log_rate_stable_subpower_error_limit D L F _ hh hD hF
  apply (hL.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  simp [Function.comp_def,logRate,L,Real.exp_log hx]

end Zeta23.Step4Compression.Native.S5
