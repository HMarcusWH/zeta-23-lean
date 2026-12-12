import Mathlib

/-! PR #333 research continuation M15/M17. New scalar proof candidates only.
This file is NOT a supplier theorem or a compiler receipt. The actual source
hypotheses must be established separately, at the exact registered types. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The selected three-quarter spectral receiver has enough translate budget
for the original interface (use log(1+b^2) >= 2*log b). -/
theorem three_quarter_translate_budget
    (c d q ell logBig : ℝ) (hd : 0 ≤ d) (hell : 64 ≤ ell)
    (hc : c ≤ 2*d) (hq : q*c ≤ (16/3:ℝ)*d*ell+c)
    (hlog : 2*ell ≤ logBig) : q*c ≤ 5*d*logBig := by
  have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 5*d by positivity)
  have h2 := mul_le_mul_of_nonneg_right hell hd
  nlinarith only [h1,h2,hc,hq,hd]

/-- The actual quartic deficit and the original coarse-height bound suffice;
no stronger x^22 height estimate is used in this scalar implication. -/
theorem three_quarter_aggregate_budget
    (b ell c d n k q L H δ Q g budget : ℝ)
    (hb : 1000 ≤ b) (hd : 0 < d) (hc : c ≤ 2*d)
    (hell : 64 ≤ ell) (hL : 1 ≤ L) (hbudget : 0 ≤ budget)
    (hLdef : L = ell*budget) (hdim : n+k=d) (hk0 : 0 ≤ k)
    (hk : k*b^4 ≤ 401*d)
    (hq : q*c ≤ (16/3:ℝ)*d*ell+c)
    (hδ : δ ≤ q*c*budget) (hH : |H| ≤ b^3)
    (hprice : Q+k*g ≤ k*(b^3/4)) :
    0<n ∧
      (2*d+n)*L+2*δ+Q+k*g-k*H ≤ 15*n*L ∧
      (2*d+n)*L+2*δ+Q+k*g-k*H ≤ n*(ell*L) := by
  have hb0 : 0 ≤ b := by linarith
  have hkb0 : 0 ≤ k*b^3 := by positivity
  have hkb3 : k*b^3 ≤ (401/1000:ℝ)*d := by
    have h := mul_le_mul_of_nonneg_right hb hkb0
    have h' : (1000:ℝ)*(k*b^3) ≤ 401*d := calc
      _ ≤ b*(k*b^3) := h
      _ = k*b^4 := by ring
      _ ≤ _ := hk
    linarith only [h']
  have hb3 : 100 ≤ b^3 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1000 by norm_num) hb 3
    norm_num at h
    linarith only [h]
  have hk1 := mul_le_mul_of_nonneg_left hb3 hk0
  have hkfrac : k ≤ d/100 := by nlinarith only [hk1,hkb3,hd]
  have hn : (99/100:ℝ)*d ≤ n := by linarith only [hdim,hkfrac]
  have hn0 : 0<n := by linarith only [hn,hd]
  have hnd : n ≤ d := by linarith only [hdim,hk0]
  have hL0 : 0 ≤ L := by linarith
  have hdL : d ≤ d*L := by
    simpa using mul_le_mul_of_nonneg_left hL hd.le
  have hbudget64 : 64*budget ≤ L := by
    rw [hLdef]
    exact mul_le_mul_of_nonneg_right hell hbudget
  have hqmul := mul_le_mul_of_nonneg_right hq hbudget
  have hcmul := mul_le_mul_of_nonneg_right hc hbudget
  have hbmul := mul_le_mul_of_nonneg_left hbudget64 hd.le
  have hdelta : 2*δ ≤ ((32/3:ℝ)+1/16)*d*L := by
    have hLeq := congrArg (fun x : ℝ => d*x) hLdef
    nlinarith only [hδ,hqmul,hcmul,hbmul,hLeq]
  have hcost : Q+k*g ≤ d*L/8 := by
    nlinarith only [hprice,hkb3,hdL,hd]
  have hnegH : -H ≤ b^3 := (neg_le_abs H).trans hH
  have hHmul := mul_le_mul_of_nonneg_left hnegH hk0
  have hcoarse : -(k*H) ≤ d*L/2 := by
    nlinarith only [hHmul,hkb3,hdL,hd]
  have hndL := mul_le_mul_of_nonneg_right hnd hL0
  have hnL := mul_le_mul_of_nonneg_right hn hL0
  have htotal : (2*d+n)*L+2*δ+Q+k*g-k*H ≤ 15*n*L := by
    nlinarith only [hdelta,hcost,hcoarse,hndL,hnL,hdL,hd]
  have h15 : 15*n*L ≤ n*(ell*L) := by
    have h := mul_le_mul_of_nonneg_right (show (15:ℝ) ≤ ell by linarith) (mul_nonneg hn0.le hL0)
    nlinarith only [h]
  exact ⟨hn0,htotal,htotal.trans h15⟩

/-- Exact old-long conversion from the actual common-completion cost.
The premise is a paired height receipt, not just a scalar price. -/
theorem old_long_of_paid_completion
    (b d n k H L V δ Q g : ℝ)
    (hb : 0 < b) (hd : 0 ≤ d) (hdim : n+k=d)
    (hnear : (1-4/b^2)*d ≤ n) (hbL : b ≤ L)
    (hprice : Q+k*g ≤ k*(b^3/4))
    (hlower : d*(H-2*L) ≤ V+2*δ+Q+k*g) :
    d*(H-3*L) ≤ V+2*δ := by
  have hk : k ≤ (4/b^2)*d := by linarith only [hnear,hdim]
  have hmul := mul_le_mul_of_nonneg_right hk (show 0 ≤ b^3/4 by positivity)
  have heq : (4/b^2*d)*(b^3/4)=d*b := by
    field_simp [hb.ne']
    <;> ring
  rw [heq] at hmul
  have hbudget := mul_le_mul_of_nonneg_left hbL hd
  linarith only [hlower,hprice,hmul,hbudget]

/-- Nonzero scaling also when the period coefficient vanishes. The factor
β/β in the donor proof is a 0-or-1 selector, not assumed equal to one. -/
theorem exists_period_unit_normalizer (β : ℂ) :
    ∃ t : ℂ, t ≠ 0 ∧ t*β = if β=0 then 0 else 1 := by
  by_cases h : β=0
  · exact ⟨1,one_ne_zero,by simp [h]⟩
  · exact ⟨β⁻¹,inv_ne_zero h,by simp [h]⟩

/-- The nonunit hook factor is paid before the local integrality readout.
Cancellation is in the ambient field, never in the valuation ring. -/
theorem paid_hook_cancel {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : V →ₗ[K] W) (C : W →ₗ[K] V) (h : K) (hh : h ≠ 0)
    (u : V) (q : W) (hCA : ∀ v, C (A v)=h • v)
    (hAu : A u=h • q) : u=C q := by
  have heq : h • u=h • C q := calc
    _ = C (A u) := (hCA u).symm
    _ = C (h • q) := by rw [hAu]
    _ = _ := by rw [map_smul]
  have hp := congrArg (fun x : V => h⁻¹ • x) heq
  simpa only [smul_smul,inv_mul_cancel₀ hh,one_smul] using hp

end Zeta23Arithmetic.Research.Step4Compression.Continuation
