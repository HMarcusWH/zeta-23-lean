import Mathlib

/-! PR333 M23: real-target greedy selection and the paid direct-rank budget.
Candidate proofs only. The actual source moment and quotient-rank joins are
separate. No spectral, short-family, or arithmetic supplier is presumed. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Young's inequality, with the exact 19/20 translate gain. -/
theorem m23_paid_rank_gain (c d t e x : ℝ) (hc : 0<c) (hd : 0<d)
    (ht : 0≤t) (he : 0≤e)
    (hx : (c/d)*(t-Real.sqrt (19*e*d*t)-2*e*d)≤x) :
    (19/20:ℝ)*(c/d)*(t-103*e*d)≤x := by
  have hroot : Real.sqrt (19*e*d*t)≤t/20+95*e*d := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [sq_nonneg (t/20-95*e*d)]
  have h := mul_le_mul_of_nonneg_left
    (show (19/20:ℝ)*(t-103*e*d)≤t-Real.sqrt (19*e*d*t)-2*e*d by
      nlinarith [hroot,mul_nonneg he hd.le]) (div_nonneg hc.le hd.le)
  calc
    _ = (c/d)*((19/20:ℝ)*(t-103*e*d)) := by ring
    _ ≤ _ := h.trans hx

/-- The target rank H is real: never charge an artificial unit of defect
when the real-valued quartic budget is smaller than one. -/
theorem m23_greedy_real_target (I : Type*) [DecidableEq I]
    (rank : Finset I → ℕ) (D H μ : ℝ) (q : ℕ)
    (hD : 0≤D) (hH : H≤D) (hμ : 0<μ) (hμ1 : μ≤1)
    (hgain : ∀ t, (rank t:ℝ)<H → ∃ i∉t,
      μ*(H-rank t)≤(rank (insert i t):ℝ)-rank t) :
    ∃ t : Finset I,t.card≤q ∧ H-rank t≤D*(1-μ)^q := by
  have hp : 0≤1-μ := sub_nonneg.mpr hμ1
  induction q with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    simp only [pow_zero,mul_one]
    linarith [show 0≤(rank ∅:ℝ) by positivity]
  | succ q ih =>
    obtain ⟨t,ht,hr⟩ := ih
    by_cases h : (rank t:ℝ)<H
    · obtain ⟨i,hi,hg⟩ := hgain t h
      refine ⟨insert i t,by rw [Finset.card_insert_of_notMem hi]; omega,?_⟩
      calc
        _ ≤ (1-μ)*(H-rank t) := by nlinarith only [hg]
        _ ≤ (1-μ)*(D*(1-μ)^q) := mul_le_mul_of_nonneg_left hr hp
        _ = _ := by rw [pow_succ]; ring
    · exact ⟨t,by omega,le_trans (sub_nonpos.mpr (le_of_not_gt h)) (by positivity)⟩

/-- Selection from a direct rank-gain inequality, without an eigendecomposition
or a rounded target rank. The gain is for the same selected span. -/
theorem m23_direct_selection (I : Type*) [DecidableEq I]
    (rank : Finset I → ℕ) (b c d : ℝ)
    (hb : 1000≤b) (hc : 0<c) (hd : 0<d)
    (hdc : (1-6/b^4)*c≤d)
    (hgain : ∀ t, (rank t:ℝ)<(1-103/b^4)*d → ∃ i∉t,
      (19/20:ℝ)*(c/d)*((1-103/b^4)*d-rank t)≤
        (rank (insert i t):ℝ)-rank t) :
    ∃ t : Finset I,
      (t.card:ℝ)*c≤(80/19:ℝ)*d*Real.log b+c ∧
      (1-104/b^4)*d≤rank t := by
  have hb0 : 0<b := by linarith
  have hb4 : (120:ℝ)≤b^4 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 4
    norm_num at h
    linarith
  have h6 : 6/b^4≤(1/20:ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
  let H := (1-103/b^4)*d
  let μ := (19/20:ℝ)*(c/d)
  have hμ : 0<μ := by dsimp [μ]; positivity
  have hμ1 : μ≤1 := by
    have h := mul_le_mul_of_nonneg_right (show (19/20:ℝ)≤1-6/b^4 by linarith) hc.le
    dsimp [μ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hd).mpr (by linarith only [h,hdc])
  have hH : H≤d := by
    dsimp [H]
    have h := mul_le_mul_of_nonneg_right (sub_le_self 1 (show 0≤(103:ℝ)/b^4 by positivity)) hd.le
    simpa using h
  have hlog : 0≤Real.log b := Real.log_nonneg (by linarith)
  let q := Nat.ceil (4*Real.log b/μ)
  obtain ⟨t,ht,hr⟩ := m23_greedy_real_target I rank d H μ q hd.le hH hμ hμ1 hgain
  have hq : 4*Real.log b≤(q:ℝ)*μ := (div_le_iff₀ hμ).mp (Nat.le_ceil _)
  have hbase : 1-μ≤Real.exp (-μ) := by linarith [Real.add_one_le_exp (-μ)]
  have hp : (1-μ)^q≤(b^4)⁻¹ := calc
    _ ≤ (Real.exp (-μ))^q := pow_le_pow_left₀ (sub_nonneg.mpr hμ1) hbase _
    _ = Real.exp (-(q:ℝ)*μ) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(4*Real.log b)) := Real.exp_le_exp.mpr (by linarith)
    _ = (b^4)⁻¹ := by
      have hpow : Real.exp (4*Real.log b)=b^4 := by
        calc
          _ = (Real.exp (Real.log b))^4 := by rw [← Real.exp_nat_mul]; norm_num
          _ = _ := by rw [Real.exp_log hb0]
      rw [Real.exp_neg,hpow]
  have hceil : (t.card:ℝ)≤4*Real.log b/μ+1 :=
    le_of_lt ((show (t.card:ℝ)≤(q:ℝ) by exact_mod_cast ht).trans_lt
      (Nat.ceil_lt_add_one (div_nonneg (by positivity) hμ.le)))
  have hcost := mul_le_mul_of_nonneg_right hceil hc.le
  have hformula : (4*Real.log b/μ+1)*c=(80/19:ℝ)*d*Real.log b+c := by
    dsimp [μ]
    field_simp [hc.ne',hd.ne'] <;> ring_nf
  rw [hformula] at hcost
  refine ⟨t,?_,?_⟩
  · convert hcost using 1 <;> ring_nf
  · have hbound := hr.trans (mul_le_mul_of_nonneg_left hp hd.le)
    have htarget : (1-104/b^4)*d ≤ (rank t:ℝ) := by
      calc
        _ = H-d*(b^4)⁻¹ := by dsimp [H]; ring
        _ ≤ _ := by linarith only [hbound]
    convert htarget using 1 <;> simp only [inv_pow] <;> ring_nf

/-- The sharper direct rank budget pays the same common completion and old
coarse height, without assuming the actual existence of either witness. -/
theorem m23_aggregate_twelve
    (b ell c d n k q L H δ Q g budget : ℝ)
    (hb : 1000≤b) (hd : 0<d) (hc : c≤2*d)
    (hell : 64≤ell) (hL : 1≤L) (hbudget : 0≤budget)
    (hLdef : L=ell*budget) (hdim : n+k=d) (hk0 : 0≤k)
    (hk : k*b^4≤104*d)
    (hq : q*c≤(80/19:ℝ)*d*ell+c)
    (hδ : δ≤q*c*budget) (hH : |H|≤b^3)
    (hprice : Q+k*g≤k*(b^3/4)) :
    0<n ∧ (2*d+n)*L+2*δ+Q+k*g-k*H≤12*n*L ∧
      (2*d+n)*L+2*δ+Q+k*g-k*H≤n*(ell*L) := by
  have hb0 : 0≤b := by linarith
  have hkb3 : k*b^3≤(104/1000:ℝ)*d := by
    have h := mul_le_mul_of_nonneg_right hb (show 0≤k*b^3 by positivity)
    have h' : (1000:ℝ)*(k*b^3)≤104*d := calc
      _ ≤ b*(k*b^3) := h
      _ = k*b^4 := by ring
      _ ≤ _ := hk
    linarith only [h']
  have hb3 : (100:ℝ)≤b^3 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤1000 by norm_num) hb 3
    norm_num at h
    linarith
  have hkfrac : k≤d/100 := by
    nlinarith only [mul_le_mul_of_nonneg_right hb3 hk0,hkb3,hd]
  have hn : (99/100:ℝ)*d≤n := by linarith
  have hn0 : 0<n := by linarith
  have hnd : n≤d := by linarith
  have hL0 : 0≤L := by linarith
  have hdL : d≤d*L := by simpa using mul_le_mul_of_nonneg_left hL hd.le
  have hbudget64 : 64*budget≤L := by rw [hLdef]; exact mul_le_mul_of_nonneg_right hell hbudget
  have hqmul := mul_le_mul_of_nonneg_right hq hbudget
  have hcmul := mul_le_mul_of_nonneg_right hc hbudget
  have hbmul := mul_le_mul_of_nonneg_left hbudget64 hd.le
  have hdelta : 2*δ≤((160/19:ℝ)+1/16)*d*L := by
    have hLeq := congrArg (fun x : ℝ=>d*x) hLdef
    nlinarith only [hδ,hqmul,hcmul,hbmul,hLeq]
  have hcost : Q+k*g≤(13/500:ℝ)*d*L := by
    nlinarith only [hprice,hkb3,hdL]
  have hcoarse : -(k*H)≤(13/125:ℝ)*d*L := by
    have h := mul_le_mul_of_nonneg_left ((neg_le_abs H).trans hH) hk0
    nlinarith only [h,hkb3,hdL]
  have hnL := mul_le_mul_of_nonneg_right hn hL0
  have hndL := mul_le_mul_of_nonneg_right hnd hL0
  have htotal : (2*d+n)*L+2*δ+Q+k*g-k*H≤12*n*L := by
    nlinarith only [hdelta,hcost,hcoarse,hnL,hndL,hdL,hd]
  have h12 : 12*n*L≤n*(ell*L) := by
    have h := mul_le_mul_of_nonneg_right (show (12:ℝ)≤ell by linarith) (mul_nonneg hn0.le hL0)
    nlinarith only [h]
  exact ⟨hn0,htotal,htotal.trans h12⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
