import Zeta23.Step4Compression.Native.S5.LocalVolterra

noncomputable section
open Real Polynomial Set MeasureTheory
open scoped BigOperators
open Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.S5

/-- Real polynomial primitive with zero constant coefficient. -/
def realPrimitive (p : Polynomial ℝ) : Polynomial ℝ :=
  p.sum fun n a=>Polynomial.monomial (n+1) (a/(n+1:ℝ))

theorem realPrimitive_derivative (p : Polynomial ℝ) :
    (realPrimitive p).derivative=p := by
  classical
  unfold realPrimitive
  rw [Polynomial.sum_def,Polynomial.derivative_sum]
  calc
    _ = ∑ n ∈ p.support,Polynomial.monomial n (p.coeff n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Polynomial.derivative_monomial_succ]
      congr 1
      field_simp
    _ = p := Polynomial.sum_monomial_eq p

theorem realPrimitive_degree (p : Polynomial ℝ) :
    (realPrimitive p).natDegree≤p.natDegree+1 := by
  classical
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [realPrimitive,Polynomial.sum_def,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n hn
  have hn' := Polynomial.le_natDegree_of_mem_supp n hn
  rw [Polynomial.coeff_monomial,if_neg (by omega : n+1≠m)]

/-- On a bounded-degree polynomial space, D+c is invertible when c is
nonzero. The recursion is coefficient-exact, and does not increase degree. -/
theorem exists_real_exp_primitive (c : ℝ) (hc : c≠0) (n : ℕ) :
    ∀ p : Polynomial ℝ,p.natDegree≤n →
      ∃ q : Polynomial ℝ,q.natDegree≤n ∧ q.derivative+Polynomial.C c*q=p := by
  induction n with
  | zero =>
    intro p hp
    have hp' : p.natDegree=0 := by omega
    refine ⟨Polynomial.C c⁻¹*p,(Polynomial.natDegree_C_mul_le _ _).trans hp,?_⟩
    rw [Polynomial.derivative_C_mul,Polynomial.derivative_of_natDegree_zero hp',mul_zero,zero_add]
    rw [← mul_assoc,← Polynomial.C_mul,mul_inv_cancel₀ hc,Polynomial.C_1,one_mul]
  | succ n ih =>
    intro p hp
    have hd : p.derivative.natDegree≤n := by
      have hh := Polynomial.natDegree_derivative_le p
      omega
    obtain ⟨q,hq,he⟩ := ih p.derivative hd
    refine ⟨Polynomial.C c⁻¹*(p-q),?_ ,?_⟩
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le hp (hq.trans (Nat.le_succ n))))
    · rw [Polynomial.derivative_C_mul,Polynomial.derivative_sub,← mul_assoc,
        ← Polynomial.C_mul,mul_inv_cancel₀ hc,Polynomial.C_1,one_mul]
      have h : p.derivative-q.derivative=Polynomial.C c*q := by
        rw [← he]
        ring
      rw [h,← mul_assoc,← Polynomial.C_mul,inv_mul_cancel₀ hc,Polynomial.C_1,one_mul]
      ring


theorem real_poly_integral (p : Polynomial ℝ) (U t : ℝ) :
    (∫ u in U..t,p.eval u)=(realPrimitive p).eval t-(realPrimitive p).eval U := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    simpa only [realPrimitive_derivative] using (realPrimitive p).hasDerivAt u
  · exact p.continuous.intervalIntegrable _ _

theorem real_exp_poly_integral (c : ℝ) (p q : Polynomial ℝ)
    (h : q.derivative+Polynomial.C c*q=p) (U t : ℝ) :
    (∫ u in U..t,exp (c*u)*p.eval u)=
      exp (c*t)*q.eval t-exp (c*U)*q.eval U := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    have hd := (((hasDerivAt_id u).const_mul c).exp).fun_mul (q.hasDerivAt u)
    have he := congrArg (fun r : Polynomial ℝ=>r.eval u) h
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at he
    refine hd.congr_deriv ?_
    simp only [id, mul_one]
    rw [←he]
    ring
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      p.continuous).intervalIntegrable _ _

/-- The order-one Volterra primitive maps the actual real background
space into the next space. The lower-endpoint constants and both
opposite exponential modes are paid explicitly. -/
theorem background_green_one_primitive (j : ℕ) (U : ℝ) (B : ℝ→ℝ)
    (hB : background j B) :
    ∃ C : ℝ→ℝ,background (j+1) C ∧
      ∀ t≥U,C t=∫ u in U..t,green 1 (t-u)*B u := by
  obtain ⟨p,q,hp,hq,hB⟩ := hB
  obtain ⟨P,hP,hPe⟩ := exists_real_exp_primitive (1:ℝ) one_ne_zero (j+1) p hp
  obtain ⟨Q,hQ,hQe⟩ := exists_real_exp_primitive (-1:ℝ) (by norm_num) (j+1) q hq
  let I := realPrimitive p
  let J := realPrimitive q
  let A := I-Polynomial.C (I.eval U+exp (-U)*Q.eval U)-P
  let D := Q+Polynomial.C (exp U*P.eval U+J.eval U)-J
  let C (t : ℝ) := exp (t/2)*A.eval t+exp (-t/2)*D.eval t
  have hI : I.natDegree≤j+2 := (realPrimitive_degree p).trans (by omega)
  have hJ : J.natDegree≤j+2 := (realPrimitive_degree q).trans (by omega)
  have hA : A.natDegree≤j+2 := by
    dsimp [A]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le hI ((Polynomial.natDegree_C _).trans_le (Nat.zero_le _)))
    · omega
  have hD : D.natDegree≤j+2 := by
    dsimp [D]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (hQ.trans (Nat.le_succ _)) ((Polynomial.natDegree_C _).trans_le (Nat.zero_le _)))
    · exact hJ
  refine ⟨C,⟨A,D,by omega,by omega,fun _=>rfl⟩,?_⟩
  intro t ht
  let f (u : ℝ) := p.eval u
  let g (u : ℝ) := exp (-u)*q.eval u
  let h (u : ℝ) := exp u*p.eval u
  let k (u : ℝ) := q.eval u
  have hf : Continuous f := p.continuous
  have hg : Continuous g := (Real.continuous_exp.comp continuous_neg).mul q.continuous
  have hh : Continuous h := Real.continuous_exp.mul p.continuous
  have hk : Continuous k := q.continuous
  have he : (∫ u in U..t,green 1 (t-u)*B u)=
      ∫ u in U..t,exp (t/2)*(f u+g u)-exp (-t/2)*(h u+k u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    change causalGreenOne (t-u)*B u=_
    rw [causalGreenOne,if_pos (sub_nonneg.mpr hu.2),hB]
    dsimp [f,g,h,k]
    rw [show (t-u)/2=t/2+(-u/2) by ring,Real.exp_add,
      show -(t-u)/2= -t/2+u/2 by ring,Real.exp_add,
      show exp (-u)=exp (-u/2)*exp (-u/2) by rw [←Real.exp_add]; congr 1 <;> ring,
      show exp u=exp (u/2)*exp (u/2) by rw [←Real.exp_add]; congr 1 <;> ring]
    have hprod : exp (-u/2)*exp (u/2)=1 := by
      rw [←Real.exp_add,show -u/2+u/2=0 by ring,Real.exp_zero]
    nlinarith only [hprod, congrArg (fun x : ℝ=>x*exp (t/2)*p.eval u) hprod,
      congrArg (fun x : ℝ=>x*exp (-t/2)*q.eval u) hprod]
  have hP' : (∫ u in U..t,h u)=exp t*P.eval t-exp U*P.eval U := by
    simpa [h] using real_exp_poly_integral 1 p P hPe U t
  have hQ' : (∫ u in U..t,g u)=exp (-t)*Q.eval t-exp (-U)*Q.eval U := by
    simpa [g] using real_exp_poly_integral (-1) q Q hQe U t
  have hfg : IntervalIntegrable (fun u => exp (t/2)*(f u+g u)) volume U t :=
    ((hf.add hg).const_mul _).intervalIntegrable _ _
  have hhk : IntervalIntegrable (fun u => exp (-t/2)*(h u+k u)) volume U t :=
    ((hh.add hk).const_mul _).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_sub hfg hhk,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_add (hh.intervalIntegrable _ _) (hk.intervalIntegrable _ _),
    show (∫ u in U..t,f u)=I.eval t-I.eval U from real_poly_integral p U t,
    show (∫ u in U..t,k u)=J.eval t-J.eval U from real_poly_integral q U t,hP',hQ']
  have hplus : exp (t/2)*exp (-t)=exp (-t/2) := by
    rw [←Real.exp_add]; congr 1 <;> ring
  have hminus : exp (-t/2)*exp t=exp (t/2) := by
    rw [←Real.exp_add]; congr 1 <;> ring
  simp only [C,A,D,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_C]
  nlinarith only [congrArg (fun x : ℝ => x * Q.eval t) hplus,
    congrArg (fun x : ℝ => x * P.eval t) hminus]

end Zeta23.Step4Compression.Native.S5
