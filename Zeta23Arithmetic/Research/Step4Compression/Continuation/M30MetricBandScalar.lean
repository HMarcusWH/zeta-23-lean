import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M30: scalar consequences of the M28 direct mass estimate for a
band-normalized metric. These are uncompiled candidate proofs. The actual
source spectral bands, mixed-column rank and coarse-angle receipts are
separate hypotheses, not established by this module. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Keep the smaller M28 ramification price and use a strict large-test
margin of 1/200. No lower bound on the actual lift Gram is used here. -/
theorem m30_band_test_margin
    (b d t : ℝ) (hb : 1000 ≤ b) (hd : 0 < d)
    (ht : 2*d/b^2 ≤ t) :
    Real.sqrt (19*d*t/b^4) + (1001/1000:ℝ)*d/b^4 ≤ t/200 := by
  have hb0 : 0 < b := by linarith
  have ht0 : 0 < t := (by positivity : 0 < 2*d/b^2).trans_le ht
  have htd : 2*d ≤ t*b^2 := (div_le_iff₀ (by positivity)).mp ht
  have hrad : 19*d*t/b^4 ≤ (4*t/b)^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h1 := mul_le_mul_of_nonneg_right htd ht0.le
    have he : (4*t/b)^2*b^4 = 16*t*t*b^2 := by
      field_simp [hb0.ne'] <;> ring
    rw [he]
    nlinarith only [h1, mul_nonneg ht0.le hd.le]
  have hs : Real.sqrt (19*d*t/b^4) ≤ 4*t/b :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hrad⟩
  have hsmall : 3*d/b^4 ≤ 3*t/(2*b^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right htd (show 0 ≤ 3*b^2 by positivity)
    nlinarith only [h]
  have hsmall' : (1001/1000:ℝ)*d/b^4 ≤ 3*d/b^4 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [hd]
  have h4 : 4*t/b ≤ t/250 := by
    apply (div_le_iff₀ hb0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb ht0.le]
  have h3 : 3*t/(2*b^2) ≤ t/1000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hb2 : (1500:ℝ) ≤ b^2 := by
      nlinarith only [hb, sq_nonneg (b-1000)]
    nlinarith only [mul_le_mul_of_nonneg_right hb2 ht0.le]
  linarith only [hs,hsmall,hsmall',h4,h3]

/-- The direct trace lower on a large tested subspace. -/
theorem m30_band_large_mass
    (b c d t x : ℝ) (hb : 1000 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (ht : 2*d/b^2 ≤ t)
    (hx : (c/d)*(t-Real.sqrt (19*d*t/b^4)-(1001/1000:ℝ)*d/b^4) ≤ x) :
    (199/200:ℝ)*((c/d)*t) ≤ x := by
  have hmargin := m30_band_test_margin b d t hb hd ht
  have h := mul_le_mul_of_nonneg_left (show (199/200:ℝ)*t ≤
    t-Real.sqrt (19*d*t/b^4)-(1001/1000:ℝ)*d/b^4 by linarith only [hmargin])
    (div_nonneg hc.le hd.le)
  calc
    _ = (c/d)*((199/200:ℝ)*t) := by ring
    _ ≤ _ := h.trans hx

/-- Rank repair with any certified within-band condition bound. The
transport inequality is the separate finite-dimensional geometry input. -/
theorem m30_band_rank_tail
    (b c d t x y loss kappa : ℝ)
    (hb : 1000 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (ht : 2*d/b^2 ≤ t)
    (hk : 1 ≤ kappa) (hkmax : kappa ≤ 199/50)
    (hx : (c/d)*(t-Real.sqrt (19*d*t/b^4)-(1001/1000:ℝ)*d/b^4) ≤ x)
    (hloss : loss ≤ (199/(100*kappa)-1/2)*c/b^2)
    (htransport : x/kappa-loss ≤ y)
    (hy : y < (c/d)*t/4) : False := by
  have hk0 : 0 < kappa := by linarith
  have hb0 : 0 < b := by linarith
  let u := (c/d)*t
  let m := (199/200:ℝ)/kappa-1/4
  have hm : 0 ≤ m := by
    dsimp [m]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hk0).mpr
    linarith only [hkmax]
  have hu : 2*c/b^2 ≤ u := by
    have h := mul_le_mul_of_nonneg_left ht (div_nonneg hc.le hd.le)
    have he : c/d*(2*d/b^2)=2*c/b^2 := by
      field_simp [hd.ne',hb0.ne'] <;> ring
    rw [he] at h
    exact h
  have hmhu := mul_le_mul_of_nonneg_left hu hm
  have hprice : loss ≤ m*u := by
    have he : m*(2*c/b^2)=(199/(100*kappa)-1/2)*c/b^2 := by
      dsimp [m]
      field_simp [hk0.ne',hb0.ne'] <;> ring
    rw [he] at hmhu
    exact hloss.trans hmhu
  have hx' : (199/200:ℝ)*u ≤ x := m30_band_large_mass b c d t x hb hc hd ht hx
  have hxd := div_le_div_of_nonneg_right hx' hk0.le
  have hxy : (m+1/4)*u ≤ x/kappa := by
    have he : (m+1/4)*u=((199/200:ℝ)*u)/kappa := by
      dsimp [m]; ring
    rwa [he]
  have hy' : y < u/4 := hy
  nlinarith only [hxy,hprice,htransport,hy']

/-- Alternative fixed-kappa=2 angle receiver. The angle is for the
coarse band-rescaling map, not the full lift. The HS comparison and
actual weighted cross-band estimate are explicit upstream obligations. -/
theorem m30_band_angle_tail
    (b c d t x y eta : ℝ)
    (hb : 1000 ≤ b) (hc : 0 < c) (hd : 0 < d)
    (ht : 2*d/b^2 ≤ t)
    (hx : (c/d)*(t-Real.sqrt (19*d*t/b^4)-(1001/1000:ℝ)*d/b^4) ≤ x)
    (hy0 : 0 ≤ y) (hy : y < (c/d)*t/4)
    (heta0 : 0 ≤ eta) (heta : eta ≤ (4/25:ℝ)*c/b^2)
    (htri : Real.sqrt x ≤ Real.sqrt (2*y)+Real.sqrt eta) : False := by
  have hb0 : 0 < b := by linarith
  have ht0 : 0 < t := (by positivity : 0 < 2*d/b^2).trans_le ht
  let u := (c/d)*t
  have hu : 0 < u := by dsimp [u]; positivity
  have hx' : (199/200:ℝ)*u ≤ x := m30_band_large_mass b c d t x hb hc hd ht hx
  have hx0 : 0 ≤ x := (mul_nonneg (by norm_num) hu.le).trans hx'
  have hxu : (199/200:ℝ)*Real.sqrt u ≤ Real.sqrt x := by
    have hh : ((199/200:ℝ)*Real.sqrt u)^2 ≤ x := by
      rw [mul_pow,Real.sq_sqrt hu.le]
      nlinarith only [hx',hu]
    have he := Real.sq_sqrt hx0
    by_contra! h
    have hlt := sq_lt_sq' (show -((199/200:ℝ)*Real.sqrt u) < Real.sqrt x by
      have := Real.sqrt_pos.2 hu
      linarith [Real.sqrt_nonneg x]) h
    linarith only [hlt,hh,he]
  have hyu : Real.sqrt (2*y) < (71/100:ℝ)*Real.sqrt u := by
    have hysq := Real.sq_sqrt (show 0 ≤ 2*y by positivity)
    have husq := Real.sq_sqrt hu.le
    by_contra! hh
    have hsq := pow_le_pow_left₀ (show 0 ≤ (71/100:ℝ)*Real.sqrt u by positivity) hh 2
    rw [mul_pow,husq,hysq] at hsq
    nlinarith only [hsq,show y < u/4 from hy,hu]
  have hgap : (57/200:ℝ)*Real.sqrt u < Real.sqrt eta := by
    linarith only [hxu,hyu,htri]
  have hsquare := sq_lt_sq' (show -Real.sqrt eta < (57/200:ℝ)*Real.sqrt u by
    have := Real.sqrt_pos.2 hu
    linarith [Real.sqrt_nonneg eta]) hgap
  rw [mul_pow,Real.sq_sqrt hu.le,Real.sq_sqrt heta0] at hsquare
  have hmin : 2*c/b^2 ≤ u := by
    have h := mul_le_mul_of_nonneg_left ht (div_nonneg hc.le hd.le)
    have he : c/d*(2*d/b^2)=2*c/b^2 := by
      field_simp [hd.ne',hb0.ne'] <;> ring
    rw [he] at h
    exact h
  have hmin' := mul_le_mul_of_nonneg_left hmin (show 0 ≤ (57/200:ℝ)^2 by positivity)
  have hgap' : (3249/20000:ℝ)*(c/b^2) < eta := calc
    _ = (57/200:ℝ)^2*(2*c/b^2) := by ring
    _ ≤ _ := hmin'
    _ < eta := hsquare
  have heta' : eta ≤ (4/25:ℝ)*(c/b^2) := by
    convert heta using 1 <;> ring
  linarith only [hgap',heta',show 0 < c/b^2 by positivity]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
