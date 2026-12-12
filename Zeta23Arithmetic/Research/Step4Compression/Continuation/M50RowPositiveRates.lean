import Zeta23Arithmetic.Research.Step4Compression.S3.LongFormsOfRowPos
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRates
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50RestrictedSelectorData
import Zeta23.Step4Compression.Common.RateLemmas

/-! Propagate the selected prefix's positive row dimension through the M49
23/2 price and the M50 rebased prime-error estimates. The tagged receipt is
fixed before its local index, quotient height and determinant price are used. -/
noncomputable section
open Real Set Filter Finset Module Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The selected prefix supplies both the positive dimension for the reciprocal
height and the index price for this 23/2 bound. -/
theorem m49_remainder_eleven_half_of_row_pos {P : Parameters} (D : Data P) (r : M49TaggedReceipt D) :
    D.m * D.remainder ≤ (23/2 : ℝ) * (D.logB * D.budget) := by
  let p := r.prefix
  let w := r.completion
  have hdim : (p.w.basis.n : ℝ) + (w.k : ℝ) = D.rowDim := by exact_mod_cast w.dim_eq.symm
  have hn : 0 < (p.w.basis.n : ℝ) := by exact_mod_cast p.n_pos
  have hf : HeightLe (m49PrefixV D p + 2*m49PrefixDelta D p +
      (m49Q D w.k + (w.k : ℝ)*m49G D)) (fun ι => D.𝔷 (w.θ ι) / D.𝔷 1) := by
    convert m49_forward_height w using 1 <;> ring
  have hlow := S4.defect_priced_height_cancel D.rowDim D.mainHeight (D.logB*D.budget)
    (m49PrefixV D p) (m49PrefixDelta D p) (m49Q D w.k + (w.k : ℝ)*m49G D)
    (fun ι => D.𝔷 (w.θ ι)) (D.𝔷 (1 : D.MFoldTwist)) (m49_vol_nonzero w).1
    (m49_vol_nonzero w).2 (Data.s3_heightLe_volume_ratio_sq_of_row_pos w.fit p.d_pos) hf
  have hprice := m50_tagged_exact_budget P D r
  exact m49_scalar_cancel D.rowDim p.w.basis.n w.k D.mainHeight
    (D.logB * D.budget) (D.m * D.remainder) (m49PrefixV D p) (m49PrefixDelta D p)
    (m49Q D w.k + (w.k : ℝ) * m49G D) hdim hn rfl hlow
    (by dsimp only [p, w]; linarith only [hprice])

/-- Both output prices from the same literal receipt. -/
theorem m50_tagged_rate_of_row_pos (P : Parameters) (D : Data P) (r : M49TaggedReceipt D) (ε : ℝ)
    (hlog : D.logB = D.x^ε) (hthick : (towerDeg D.s:ℝ)/D.logB ≤ #D.thick)
    (ht : 0 < (#D.thick:ℝ)) :
    primeError P.d P.N₀ D.x-primeError P.d P.N₀ D.x₁+
      (towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 D.x₁≤
      ((23/2:ℝ)*(P.N₀.totient:ℝ))*D.x^(-1/2+5*ε) :=
  m50_paid_residual P D ε (23/2) (by norm_num) hlog hthick ht (m49_remainder_eleven_half_of_row_pos D r)

theorem m50_wide_rates_of_row_pos (supply : M50TaggedSupply) (P : Parameters) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε<1/100) : ∀ᶠ x : ℝ in atTop, M50WideRateAt P ε x := by
  filter_upwards [m50_tagged_wide supply P ε hε hε1,eventually_ge_atTop (2:ℝ)] with x hx hx2
  obtain ⟨D,hDx,hlog,hU,hsq,hthick,ht,hA,hAe,hwin⟩ := hx
  have hX : log x = D.logX := by rw [← hDx]; exact Real.log_exp _
  have hT : (1e6:ℝ)*log x = 1e6*D.logX := by rw [hX]
  refine ⟨hx2,by simpa only [hT,← hU] using hsq,
    (towerDeg D.s:ℝ)/#D.thick,by positivity,by simpa only [hlog] using hA,
    by simpa only [hT] using hAe,?_⟩
  intro u hu
  have hu' : u ∈ Icc (1e6*D.logX) D.logX₁ := by simpa only [hT,← hU] using hu
  obtain ⟨hv,⟨r⟩⟩ := hwin u hu'
  let D' := rebase D u hv
  have hlog' : D'.logB = D'.x^ε := by change D.logB = D.x^ε; rwa [hDx]
  have hp := m50_tagged_rate_of_row_pos P D' r ε hlog' hthick ht
  change primeError P.d P.N₀ D.x-primeError P.d P.N₀ (exp u)+
    (towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 (exp u)≤
    ((23/2:ℝ)*(P.N₀.totient:ℝ))*D.x^(-1/2+5*ε) at hp
  rwa [hDx] at hp


/-- At fixed ε, use precisely the A chosen by the first-scale receipt. -/
theorem m50_upper_at_epsilon_of_row_pos (supply : M50TaggedSupply) (P : Parameters) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε<1/100) (selector : M50SelectorAt P ε) :
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x≤
      ((23/2:ℝ)*(P.N₀.totient:ℝ))*x^(-1/2+5*ε)+x^(-1/2:ℝ) := by
  filter_upwards [m50_wide_rates_of_row_pos supply P ε hε hε1,selector] with x hx hw
  obtain ⟨hx2,hsq,A,ha0,ha1,hae,hall⟩ := hx
  obtain ⟨u,hu,hsel⟩ := hw A ⟨ha0,ha1⟩
  have hres := hall u hu
  linarith only [hsel,hres]

theorem m50_parameter_tolerance_of_row_pos (supply : M50TaggedSupply) (schedule : M50SelectorSchedule)
    (P : Parameters) (η : ℝ) (hη : 0<η) :
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x≤x^(-1/2+η) := by
  obtain ⟨ε,hε,hε1,hgap,hsel⟩ := schedule P η hη
  let C : ℝ := (23/2:ℝ)*(P.N₀.totient:ℝ)
  obtain ⟨B,hB⟩ := eventual_strict_power_gap (-1/2+η) (-1/2+5*ε) (C+1) (by linarith)
  filter_upwards [m50_upper_at_epsilon_of_row_pos supply P ε hε hε1 hsel,
    eventually_ge_atTop B,eventually_ge_atTop (2:ℝ)] with x hx hxB hx2
  have htail : x^(-1/2:ℝ)≤x^(-1/2+5*ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpoint : primeError P.d P.N₀ x≤(C+1)*x^(-1/2+5*ε) := by
    change primeError P.d P.N₀ x≤C*x^(-1/2+5*ε)+x^(-1/2:ℝ) at hx
    nlinarith only [hx,htail]
  exact hpoint.trans (hB x hxB).le


/-- Source-specific tolerance, not a generic selector or an RH terminal. -/
theorem m50_allowed_tolerance_of_row_pos (supply : M50TaggedSupply) (schedule : M50SelectorSchedule) :
    AllowedToleranceUpper := by
  intro d hd η hη
  have hmod : (d:ℕ)%18480=9239 := by
    have hm : (d:ℕ)≡9239 [MOD 18480] :=
      (ZMod.natCast_eq_natCast_iff (d:ℕ) 9239 18480).1 hd
    simpa [Nat.ModEq] using hm
  let P : Parameters := ⟨18480,d,dvd_refl _,d.2,by constructor <;> omega⟩
  exact m50_parameter_tolerance_of_row_pos supply schedule P η hη

end Zeta23Arithmetic.Research.Step4Compression.Continuation
