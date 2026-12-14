import Mathlib

/-! PR333 research candidate: the scalar one-sided projection-loss receiver.
The Hilbert-Schmidt inequality and actual Rallis/Hecke bound must be
proved separately. Not compiled, no supplier promotion. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The large-test-subspace margin from the M11 trace bound.
The error estimates are expressed as scaled inequalities to avoid
assuming the low spectral projector has positive rank in the conclusion. -/
theorem m20_large_test_margin
    (b d t : ℝ) (hb : 1000 ≤ b) (hd : 0 < d)
    (ht : 2*d/b^2 ≤ t) :
    Real.sqrt (19*d*t/b^4) + 3*d/b^4 ≤ t/100 := by
  have hb0 : 0 < b := by linarith
  have ht0 : 0 < t := (by positivity : 0 < 2*d/b^2).trans_le ht
  have htd : 2*d ≤ t*b^2 := (div_le_iff₀ (by positivity)).mp ht
  have hrad : 19*d*t/b^4 ≤ (4*t/b)^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h1 := mul_le_mul_of_nonneg_right htd ht0.le
    have he : (4*t/b)^2*b^4 = 16*t*t*b^2 := by field_simp [hb0.ne']; ring
    rw [he]
    nlinarith only [h1, mul_nonneg ht0.le hd.le]
  have hs : Real.sqrt (19*d*t/b^4) ≤ 4*t/b :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hrad⟩
  have hsmall : 3*d/b^4 ≤ 3*t/(2*b^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right htd (show 0 ≤ 3*b^2 by positivity)
    nlinarith only [h]
  have h4 : 4*t/b ≤ t/250 := by
    apply (div_le_iff₀ hb0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb ht0.le]
  have h3 : 3*t/(2*b^2) ≤ t/1000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hb2 : (1500:ℝ) ≤ b^2 := by
      nlinarith only [hb, sq_nonneg (b-1000)]
    nlinarith only [mul_le_mul_of_nonneg_right hb2 ht0.le]
  linarith only [hs,hsmall,h4,h3,ht0]

/-- If the original and lifted tested masses satisfy the one-sided
Hilbert-Schmidt triangle inequality, a quadratic loss budget excludes
a large strict-low spectral subspace. This does not construct the
actual source projector or prove the loss budget. -/
theorem m20_one_sided_tail
    (b c d t x y eta : ℝ)
    (hb : 1000 ≤ b) (hc : 0<c) (hd : 0<d)
    (ht : 2*d/b^2 ≤ t)
    (hx : (c/d)*(t-Real.sqrt (19*d*t/b^4)-3*d/b^4) ≤ x)
    (hy0 : 0 ≤ y) (hy : y < (c/d)*t/4)
    (heta0 : 0 ≤ eta) (heta : eta ≤ (12/25:ℝ)*c/b^2)
    (htri : Real.sqrt x ≤ Real.sqrt y+Real.sqrt eta) : False := by
  have hb0 : 0<b := by linarith
  have ht0 : 0<t := (by positivity : 0<2*d/b^2).trans_le ht
  let u := (c/d)*t
  have hu : 0<u := by dsimp [u]; positivity
  have hmargin := m20_large_test_margin b d t hb hd ht
  have hx' : (99/100:ℝ)*u ≤ x := by
    have h := mul_le_mul_of_nonneg_left (show (99/100:ℝ)*t ≤
      t-Real.sqrt (19*d*t/b^4)-3*d/b^4 by linarith only [hmargin])
      (div_nonneg hc.le hd.le)
    exact (by dsimp [u]; nlinarith only [h,hx] : (99/100:ℝ)*u ≤ x)
  have hxu : (99/100:ℝ)*Real.sqrt u ≤ Real.sqrt x := by
    have hh : ((99/100:ℝ)*Real.sqrt u)^2 ≤ x := by
      rw [mul_pow,Real.sq_sqrt hu.le]
      nlinarith only [hx',hu]
    have hx0 : 0 ≤ x := (mul_nonneg (by norm_num) hu.le).trans hx'
    have he := Real.sq_sqrt hx0
    by_contra! h
    have hlt := sq_lt_sq' (show -((99/100:ℝ)*Real.sqrt u) < Real.sqrt x by
      have := Real.sqrt_pos.2 hu
      linarith [Real.sqrt_nonneg x]) h
    linarith only [hlt,hh,he]
  have hyu : Real.sqrt y < Real.sqrt u/2 := by
    have hysq := Real.sq_sqrt hy0
    have husq := Real.sq_sqrt hu.le
    by_contra! hh
    have hsq := pow_le_pow_left₀ (show 0≤Real.sqrt u/2 by positivity) hh 2
    nlinarith only [hsq,hysq,husq,show y<u/4 from hy]
  have hgap : (49/100:ℝ)*Real.sqrt u < Real.sqrt eta := by
    linarith only [hxu,hyu,htri]
  have hsquare := sq_lt_sq' (show -Real.sqrt eta < (49/100:ℝ)*Real.sqrt u by
    have := Real.sqrt_pos.2 hu; linarith [Real.sqrt_nonneg eta]) hgap
  rw [mul_pow,Real.sq_sqrt hu.le,Real.sq_sqrt heta0] at hsquare
  have hmin : 2*c/b^2 ≤ u := by
    have h := mul_le_mul_of_nonneg_left ht (div_nonneg hc.le hd.le)
    have he : c/d*(2*d/b^2)=2*c/b^2 := by
      field_simp [hd.ne',hb0.ne'] <;> ring
    rw [he] at h
    exact h
  have hmin' := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (49/100:ℝ)^2 by positivity)
  have hgap' : (2401/5000:ℝ)*(c/b^2) < eta := calc
    _ = (49/100:ℝ)^2*(2*c/b^2) := by ring
    _ ≤ _ := hmin'
    _ < eta := hsquare
  have heta' : eta ≤ (12/25:ℝ)*(c/b^2) := by
    convert heta using 1 <;> ring
  linarith only [hgap',heta',show 0<c/b^2 by positivity]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
