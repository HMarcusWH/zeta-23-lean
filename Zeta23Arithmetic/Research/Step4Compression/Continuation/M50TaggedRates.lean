import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49QuotientReceipt
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50PaidResidual
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50WideRebase

/-! Same-family propagation. No old scalar endpoint is used to invent a
FullQuotientCompletion. The explicit M49 tagged supply remains a premise. -/

noncomputable section
open Real Set Filter Finset Module Parameters
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.S34Slack
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- A fixed first-scale witness; a tagged completion for each valid u.
No assertion that the same rows work for distinct rebased Data. -/
theorem m50_tagged_wide (supply : M50TaggedSupply) (P : Parameters) (ε : ℝ)
    (hε : 0<ε) (hε1 : ε<1/100) : ∀ᶠ x : ℝ in atTop, M50WideTaggedScale P ε x := by
  filter_upwards [m50_wide_first_scale_exists P ε hε hε1] with x hx
  obtain ⟨D,hx,hb,hU,hsq,hthick,ht,hA,hAe,hwin⟩ := hx
  exact ⟨D,hx,hb,hU,hsq,hthick,ht,hA,hAe,fun u hu =>
    ⟨hwin u hu,supply P (rebase D u (hwin u hu))⟩⟩

/-- The actual aggregate cost of the same tagged receipt, before projection
into the frozen weaker budget. No new witness is chosen. -/
theorem m50_tagged_exact_budget (P : Parameters) (D : Data P) (r : M49TaggedReceipt D) :
    (2*(D.rowDim:ℝ)+r.prefix.w.basis.n)*(D.logB*D.budget)+
      2*m49PrefixDelta D r.prefix+m49Q D r.completion.k+
      (r.completion.k:ℝ)*m49G D-(r.completion.k:ℝ)*D.mainHeight ≤
      (23/2:ℝ)*(r.prefix.w.basis.n:ℝ)*(D.logB*D.budget) := by
  have hp := m49_price_quarter r.completion
  have hb := m49_tagged_budget D r
  nlinarith only [hp,hb]

/-- Project the literal M49 receipt to the frozen aggregate type. Its
exact family and actual quotient completion are never reselected. -/
theorem m50_aggregate_of_tagged (P : Parameters) (D : Data P) (r : M49TaggedReceipt D) :
    ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ J Q g : ℝ),
      0<n ∧ n+k=D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
      V+2*δ≤n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)+J ∧
      FullQuotientCompletion D n k y V δ Q g ∧
      (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+J+Q+k*g-k*D.mainHeight≤
        n*(D.logB^2*D.budget) := by
  let p := r.prefix
  let w := r.completion
  let δ := m49PrefixDelta D p
  let V := m49PrefixV D p
  have hb := m50_tagged_exact_budget P D r
  have hL : 0≤D.logB*D.budget := (Data.HasLogBound.pos D).le
  have hnL : 0≤(p.w.basis.n:ℝ)*(D.logB*D.budget) := by positivity
  have hell : 64≤D.logB := D.le_of_hasLogBound
  have hweak := mul_le_mul_of_nonneg_right (show (23/2:ℝ)≤D.logB by linarith) hnL
  refine ⟨p.w.basis.n,w.k,p.w.basis.y,V,δ,2*δ,m49Q D w.k,m49G D,
    p.n_pos,w.dim_eq.symm,p.w.basis.row_independent,p.w.index,le_rfl,
    m49_quotient_receipt w,?_⟩
  change (2*(D.rowDim:ℝ)+p.w.basis.n)*(D.logB*D.budget)+
    2*δ+m49Q D w.k+(w.k:ℝ)*m49G D-(w.k:ℝ)*D.mainHeight ≤
      (23/2:ℝ)*(p.w.basis.n:ℝ)*(D.logB*D.budget) at hb
  nlinarith only [hb,hweak]

theorem m50_full_of_tagged (supply : M50TaggedSupply) : FullAggregateSupplier := by
  intro P D
  obtain ⟨r⟩ := supply P D
  exact m50_aggregate_of_tagged P D r

theorem m50_relaxed_zero_of_tagged (supply : M50TaggedSupply) :
    independent_slack_or_balanced_supplier_relaxed_power_target :=
  m26_relaxed_power_of_full (m50_full_of_tagged supply)

/-- Both output prices from the same literal receipt. -/
theorem m50_tagged_rate (P : Parameters) (D : Data P) (r : M49TaggedReceipt D) (ε : ℝ)
    (hlog : D.logB = D.x^ε) (hthick : (towerDeg D.s:ℝ)/D.logB ≤ #D.thick)
    (ht : 0 < (#D.thick:ℝ)) :
    primeError P.d P.N₀ D.x-primeError P.d P.N₀ D.x₁+
      (towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 D.x₁≤
      ((23/2:ℝ)*(P.N₀.totient:ℝ))*D.x^(-1/2+5*ε) :=
  m50_paid_residual P D ε (23/2) (by norm_num) hlog hthick ht (m49_remainder_eleven_half D r)

theorem m50_wide_rates (supply : M50TaggedSupply) (P : Parameters) (ε : ℝ)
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
  have hp := m50_tagged_rate P D' r ε hlog' hthick ht
  change primeError P.d P.N₀ D.x-primeError P.d P.N₀ (exp u)+
    (towerDeg D.s:ℝ)/#D.thick*primeError P.d 1 (exp u)≤
    ((23/2:ℝ)*(P.N₀.totient:ℝ))*D.x^(-1/2+5*ε) at hp
  rwa [hDx] at hp

end Zeta23Arithmetic.Research.Step4Compression.Continuation
