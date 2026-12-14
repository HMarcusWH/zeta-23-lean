import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! Explicit scale comparison for M25. Uncompiled candidate proofs.
Uses the literal admissible log-scale and rank bounds, not a prime-error
upper or terminal theorem. -/

noncomputable section
open Real Parameters Module
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- A stronger per-added-row price derived from the exact scale ordering.
The real m,t bounds are just the source rank bounds after casting. -/
theorem m25_exp_scale_price (X U ell m t : ℝ)
    (hX : 0≤X) (h1 : 1000000*X≤U) (h2 : 1000000*U≤ell)
    (hm0 : 0 ≤ m) (ht0 : 0 ≤ t)
    (hm : m ≤ 2*exp (X/2)) (ht : t ≤ 15*exp (5*X)) (hb : 1000 ≤ exp ell) :
    exp X^99+exp U^2*(exp ell)^2+4*m^2*t*exp X^999≤(exp ell)^3/8 := by
  let x := exp X
  let v := exp U
  let b := exp ell
  let s := exp (ell/2)
  have hx : 0<x := Real.exp_pos _
  have hb0 : 0<b := Real.exp_pos _
  have hs0 : 0<s := Real.exp_pos _
  have hU : 0 ≤ U := by linarith
  have hell : 0 ≤ ell := by linarith
  have hxpow (j : ℕ) (hj : (j:ℝ) ≤ 1000000000000) : x ^ j ≤ b := by
    dsimp [x,b]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hj hX
    linarith only [h,h1,h2]
  have h99 := hxpow 99 (by norm_num)
  have h1005 := hxpow 1005 (by norm_num)
  have hm2 : m ^ 2 ≤ 4*x := calc
    _ ≤ (2*exp (X/2)) ^ 2 := pow_le_pow_left₀ hm0 hm 2
    _ = _ := by
      rw [mul_pow,← Real.exp_nat_mul]
      have he : (2:ℝ)*(X/2)=X := by ring
      norm_num [x,he]
  have ht5 : t ≤ 15*x ^ 5 := by
    dsimp [x]
    rw [← Real.exp_nat_mul]
    simpa using ht
  have hg : 4*m ^ 2*t*x ^ 999 ≤ 240*b := calc
    _ ≤ 4*(4*x)*(15*x ^ 5)*x ^ 999 := by gcongr
    _ = 240*x ^ 1005 := by ring
    _ ≤ _ := by gcongr
  have hs2 : s ^ 2=b := by
    dsimp [s,b]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs16 : (16 : ℝ) ≤ s := by
    by_contra! h
    have h' := pow_le_pow_left₀ hs0.le h.le 2
    change 1000 ≤ b at hb
    norm_num at h'
    nlinarith only [h',hs2,hb]
  have hv : v ^ 2 ≤ s := by
    dsimp [v,s]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [h2,hell]
  have hvb : v ^ 2 ≤ b/16 := by
    have h := mul_le_mul_of_nonneg_right hs16 hs0.le
    nlinarith only [h,hs2,hv]
  have hcost : v ^ 2*b ^ 2 ≤ b ^ 3/16 := by
    have h := mul_le_mul_of_nonneg_right hvb (sq_nonneg b)
    nlinarith only [h]
  have hb' : (1000:ℝ) ≤ b := hb
  have hb2 : (3856:ℝ) ≤ b ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 1000 by norm_num) hb' 2
    norm_num at h
    linarith only [h]
  have hsmall : 241*b ≤ b ^ 3/16 := by
    have h := mul_le_mul_of_nonneg_right hb2 hb0.le
    nlinarith only [h]
  change x ^ 99+v ^ 2*b ^ 2+4*m ^ 2*t*x ^ 999 ≤ b ^ 3/8
  linarith only [h99,hg,hcost,hsmall]

/-- Literal Data instantiation, with the original 2m² square cost. -/
theorem m25_data_generator_price (P : Parameters) (D : Data P) :
    D.x^99+D.x₁^2*D.b^2+((2*D.m*D.m:ℕ):ℝ)*(2*(D.t:ℝ)*D.x^999)≤D.b^3/8 := by
  have hc : 64 ≤ P.c := (Data.c_ge (P:=P)).1
  have hX : 0 ≤ D.logX := by linarith [D.scale.1,D.scale.2.1,hc]
  have ht : (D.t:ℝ) ≤ 15*exp (5*D.logX) := by
    dsimp [Data.t]
    push_cast
    linarith [D.r_mem.2]
  have hb : 1000 ≤ D.b := D.le_of_hasLogBound
  have hMillion : (1e6 : ℝ) = (1000000 : ℝ) := by norm_num
  have h1 : (1000000 : ℝ) * D.logX ≤ D.logX₁ := by
    simpa only [hMillion] using D.scale.2.2.1
  have h2 : (1000000 : ℝ) * D.logX₁ ≤ D.logB := by
    simpa only [hMillion] using D.scale.2.2.2.1
  have h := m25_exp_scale_price D.logX D.logX₁ D.logB D.m D.t hX
    h1 h2 (by positivity) (by positivity) D.m_mem.2 ht hb
  push_cast
  convert h using 1 <;> ring

end Zeta23Arithmetic.Research.Step4Compression.Continuation
