import Zeta23.Step4Compression.Native.S5Prefix.PrefixPrice
import Zeta23.Step4Compression.Common.Displacement
import Zeta23.Step4Compression.Common.RateLemmas

noncomputable section
open Real Filter Set
open scoped Topology
open Zeta23.Step4Compression.Common Zeta23.Step4Compression.Native.S5
namespace Zeta23.Step4Compression.Native.S5Prefix

theorem standard_alpha_range (j : ℕ) (hj : 1≤j) :
    0<standardAlpha j ∧ standardAlpha j<1 := by
  have h : (1:ℝ)≤j := by exact_mod_cast hj
  unfold standardAlpha
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0<4*(j:ℝ))).mpr
    linarith

/-- Actual quadratic prefix receiver, conditional on the as-yet unproved
long quotient rate. The cofinal upper is on the existing prefixQuad, and
the entire fixed-order prefactor is paid. -/
theorem rh_of_cofinal_prefix_quad_contraction_of_rate (j : ℕ) (θ : ℝ)
    (hj : 1≤j) (_hθ0 : 0≤θ) (hθ : θ<1)
    (hr : Tendsto (fun X=>log (1+longStandard j X)/log X) atTop
      (𝓝 Zeta23.OPICATerminal.displacement))
    (hQ : quadContraction j θ) : RiemannHypothesis := by
  let a := Zeta23.OPICATerminal.displacement
  let α := standardAlpha j
  let F := quadPrice j α
  have hα := standard_alpha_range j hj
  obtain ⟨hbound,hF⟩ := long_quotient_le_prefix_quad_and_subpower j α hj hα.1 hα.2
  have ha : 0≤a := Zeta23.OPICATerminal.displacement_nonneg
  apply displacement_zero_iff_stock_rh.mp
  apply zero_of_strict_rate_contraction a θ ha hθ
  apply cofinal_upper_le_eventual_lower_limit
    (fun X=>log (1+longStandard j X)/log X) a (θ*a)
  · intro ε hε
    obtain ⟨B,hB⟩ := eventually_atTop.mp
      (hr.eventually (Ioi_mem_nhds (show a-ε<a by linarith)))
    exact ⟨B,fun X hX=>(hB X hX).le⟩
  · intro ε hε B
    let δ := ε/3
    have hδ : 0<δ := by dsimp [δ]; linarith
    obtain ⟨B',hB'⟩ := eventually_atTop.mp
      (hF.eventually (Iio_mem_nhds hδ))
    obtain ⟨X,hXB,hX,hq⟩ := hQ δ hδ (max (max B B') (exp (max 1 (log 2/(2*δ)))))
    have hT : 4≤log X := by
      simpa only [Real.log_exp] using Real.log_le_log (exp_pos (4:ℝ)) hX.1
    have hT0 : 0<log X := by linarith
    have hX0 : 0<X := (exp_pos _).trans_le hX.1
    have hTprice : log 2/(2*δ)≤log X := by
      have hh := Real.log_le_log (exp_pos _)
        ((le_max_right _ _).trans hXB)
      rw [Real.log_exp] at hh
      exact (le_max_right _ _).trans hh
    have hD : 0 ≤ longStandard j X :=
      (quotient_l1_nonneg_and_approx j X (longMobius j α X)).1
    have hF0 : 0≤F X := (quad_price_polylog j α X hj hX).1
    have hQ0 : 0≤prefixQuad α X :=
      Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hFpos : 0<1+F X := by linarith
    have hQpos : 0<1+prefixQuad α X := by linarith
    have hroot : 1+longStandard j X≤(1+F X)*(1+sqrt (prefixQuad α X)) := by
      have hd := hbound X hX
      change longStandard j X≤F X*sqrt (prefixQuad α X) at hd
      nlinarith only [hd,hF0,sqrt_nonneg (prefixQuad α X)]
    -- The harmless factor sqrt (2) in 1+sqrt Q is charged separately.
    -- Instead of spending the entire epsilon on it, derive the exact
    -- (1+D)^2 ≤ (1+F)^2 * 2 * (1+Q) inequality.
    have hlog := Real.log_le_log (by linarith : 0<1+longStandard j X) hroot
    rw [Real.log_mul hFpos.ne' (by positivity : 1+sqrt (prefixQuad α X)≠0)] at hlog
    have hsq : (1+sqrt (prefixQuad α X))^2≤2*(1+prefixQuad α X) := by
      have hs := Real.sq_sqrt hQ0
      nlinarith only [hs,sq_nonneg (sqrt (prefixQuad α X)-1)]
    have hslog := Real.log_le_log (by positivity : 0<(1+sqrt (prefixQuad α X))^2) hsq
    rw [Real.log_pow,Real.log_mul (by norm_num) hQpos.ne'] at hslog
    norm_num at hslog
    have hfp : log (1+F X)/log X<δ :=
      hB' X ((le_max_right B B').trans ((le_max_left _ _).trans hXB))
    have hfp' := (div_lt_iff₀ hT0).mp hfp
    have hq' := (div_le_iff₀ (show 0<2*log X by positivity)).mp hq
    have hc := (div_le_iff₀ (show 0<2*δ by positivity)).mp hTprice
    refine ⟨X,(le_max_left B B').trans ((le_max_left _ _).trans hXB),?_⟩
    apply (div_le_iff₀ hT0).mpr
    dsimp [δ] at hfp' hq' hc
    change log (1+prefixQuad α X)≤(θ*a+ε/3)*(2*log X) at hq'
    nlinarith only [hlog,hslog,hfp',hq',hc]

end Zeta23.Step4Compression.Native.S5Prefix
