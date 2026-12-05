import Zeta23.Step4Compression.Native.S5.SamplingTailBounds
import Zeta23.Step4Compression.Native.S5.TypeIRemoval
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Real Set Filter MeasureTheory Polynomial Finset
open scoped BigOperators Topology
namespace Zeta23.Step4Compression.Native.S5

private theorem ratEval_X' (v : ℝ) : ratEval Polynomial.X v=v := by simp [ratEval]

private theorem rational_modes_background (j : ℕ) (p q : Polynomial ℚ)
    (hp : p.natDegree≤j+1) (hq : q.natDegree≤j+1) :
    background j (smoothGreenBranch p q) :=
  ⟨p.map (algebraMap ℚ ℝ),q.map (algebraMap ℚ ℝ),
    (Polynomial.natDegree_map_le _ _).trans hp,
    (Polynomial.natDegree_map_le _ _).trans hq,fun _=>rfl⟩

private theorem rational_X_mul_degree (p : Polynomial ℚ) :
    (Polynomial.X*p).natDegree≤p.natDegree+1 := by
  calc
    _ ≤ Polynomial.X.natDegree+p.natDegree := Polynomial.natDegree_mul_le
    _ = _ := by simp [Nat.add_comm]

/-- The nonperiodic integral term is exactly a two-mode polynomial in
log z. This uses the finite positive-branch primitive, including the
lower endpoints of both ordinary and exponential antiderivatives. -/
theorem sampling_integral_background (j : ℕ) (A B : Polynomial ℚ)
    (hj : 1≤j) (hA : A.natDegree≤j-1) (hB : B.natDegree≤j-1) :
    ∃ I : ℝ→ℝ,background j I ∧
      ∀ z≥1,I(log z)=(∫ u in (1:ℝ)..z,smoothSampling A B z u) := by
  let IA := rationalPrimitive A
  let JA := rationalPrimitive (Polynomial.X*A)
  have hXB : (Polynomial.X*B).natDegree≤j :=
    (rational_X_mul_degree B).trans (by omega)
  obtain ⟨P,hP,hPe⟩ := exists_rational_exp_primitive (-1:ℚ) (by norm_num)
    (j-1) B hB
  obtain ⟨Q,hQ,hQe⟩ := exists_rational_exp_primitive (-1:ℚ) (by norm_num)
    j (Polynomial.X*B) hXB
  let p := Polynomial.X*(IA-Polynomial.C (IA.eval 0))-
    (JA-Polynomial.C (JA.eval 0))-Polynomial.X*Polynomial.C (P.eval 0)+
      Polynomial.C (Q.eval 0)
  let q := Polynomial.X*P-Q
  have hIA : IA.natDegree≤j := (rationalPrimitive_degree A).trans (by omega)
  have hJA : JA.natDegree≤j+1 := (rationalPrimitive_degree _).trans
    (by have := rational_X_mul_degree A; omega)
  have hp0 : (IA-Polynomial.C (IA.eval 0)).natDegree≤j :=
    (Polynomial.natDegree_sub_le _ _).trans (by simpa using hIA)
  have hp1 : (Polynomial.X*(IA-Polynomial.C (IA.eval 0))).natDegree≤j+1 :=
    (rational_X_mul_degree _).trans (by omega)
  have hp2 : (JA-Polynomial.C (JA.eval 0)).natDegree≤j+1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simpa using hJA)
  have hp3 : (Polynomial.X*Polynomial.C (P.eval 0)).natDegree≤j+1 :=
    (rational_X_mul_degree _).trans (by simp)
  have hp : p.natDegree≤j+1 := by
    dsimp [p]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le hp1 hp2)) hp3)
    · simp
  have hq : q.natDegree≤j+1 := by
    dsimp [q]
    apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le ((rational_X_mul_degree P).trans (by omega)) (by omega)
  refine ⟨smoothGreenBranch p q,rational_modes_background j p q hp hq,?_⟩
  intro z hz
  have hz0 : 0<z := by linarith
  let v := log z
  have hv : 0≤v := Real.log_nonneg hz
  let F (s : ℝ) := exp(v/2)*((v-s)*ratEval A s+
      exp(-s)*((v-s)*ratEval B s))
  have hg : ContinuousOn (smoothSampling A B z) (exp '' uIcc (0:ℝ) v) := by
    apply (smooth_sampling_smooth_positive A B z).continuousOn.mono
    rintro u ⟨w,hw,rfl⟩
    exact Real.exp_pos _
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f:=exp) (f':=exp) (g:=smoothSampling A B z) (a:=0) (b:=v)
    (fun x _=>Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hg
  rw [Real.exp_zero,show exp v=z from Real.exp_log hz0] at hsub
  have hreflect : (∫ w in (0:ℝ)..v,smoothSampling A B z (exp w)*exp w)=
      ∫ s in (0:ℝ)..v,F s := by
    have hh := intervalIntegral.integral_comp_sub_left F (a:=0) (b:=v) v
    rw [sub_self,sub_zero] at hh
    rw [←hh]
    apply intervalIntegral.integral_congr
    intro w hw
    unfold smoothSampling smoothGreenBranch F
    rw [Real.log_exp,show sqrt(exp w)=exp(w/2) by
      rw [Real.sqrt_eq_rpow,←Real.exp_mul]; congr 1 <;> ring]
    change w/exp(w/2)*
      (exp((v-w)/2)*ratEval A (v-w)+exp(-(v-w)/2)*ratEval B (v-w))*exp w=_
    rw [show v-(v-w)=w by ring]
    have h₁ : exp((v-w)/2)*exp w/exp(w/2)=exp(v/2) := by
      rw [←Real.exp_add,←Real.exp_sub]
      congr 1 <;> ring
    have h₂ : exp(-(v-w)/2)*exp w/exp(w/2)=exp(v/2)*exp(-(v-w)) := by
      rw [←Real.exp_add,←Real.exp_sub,←Real.exp_add]
      congr 1 <;> ring
    calc
      _ = w*(exp((v-w)/2)*exp w/exp(w/2))*ratEval A (v-w)+
        w*(exp(-(v-w)/2)*exp w/exp(w/2))*ratEval B (v-w) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  have hiA := (ratEval_continuous A).intervalIntegrable (0:ℝ) v
  have hiXA := (ratEval_continuous (Polynomial.X*A)).intervalIntegrable (0:ℝ) v
  have hiB := ((Real.continuous_exp.comp continuous_neg).mul
    (ratEval_continuous B)).intervalIntegrable (0:ℝ) v
  have hiXB := ((Real.continuous_exp.comp continuous_neg).mul
    (ratEval_continuous (Polynomial.X*B))).intervalIntegrable (0:ℝ) v
  have hform : (∫ s in (0:ℝ)..v,F s)=exp(v/2)*
      (v*(ratEval IA v-ratEval IA 0)-(ratEval JA v-ratEval JA 0)+
        v*(exp(-v)*ratEval P v-ratEval P 0)-
          (exp(-v)*ratEval Q v-ratEval Q 0)) := by
    have he : F=(fun s=>exp(v/2)*
        ((v*ratEval A s-ratEval (Polynomial.X*A) s)+
          (v*(exp(-s)*ratEval B s)-exp(-s)*ratEval (Polynomial.X*B) s))) := by
      funext s
      simp only [F,ratEval_mul,ratEval_X']
      ring
    rw [he,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hiA.const_mul v).sub hiXA) ((hiB.const_mul v).sub hiXB),
      intervalIntegral.integral_sub (hiA.const_mul v) hiXA,
      intervalIntegral.integral_sub (hiB.const_mul v) hiXB,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      rational_poly_integral A v,rational_poly_integral (Polynomial.X*A) v]
    have hP' : (∫ s in (0:ℝ)..v,exp(-s)*ratEval B s)=
        exp(-v)*ratEval P v-ratEval P 0 := by
      simpa using rational_exp_poly_integral (-1) B P hPe v
    have hQ' : (∫ s in (0:ℝ)..v,exp(-s)*ratEval (Polynomial.X*B) s)=
        exp(-v)*ratEval Q v-ratEval Q 0 := by
      simpa using rational_exp_poly_integral (-1) (Polynomial.X*B) Q hQe v
    rw [hP',hQ']
  change smoothGreenBranch p q v=_
  rw [←hsub]
  change smoothGreenBranch p q v=(∫ w in (0:ℝ)..v,smoothSampling A B z (exp w)*exp w)
  rw [hreflect,hform]
  have hx : exp(v/2)*exp(-v)=exp(-v/2) := by
    rw [←Real.exp_add]; congr 1 <;> ring
  unfold smoothGreenBranch
  simp only [p,q,ratEval_add,ratEval_sub,ratEval_mul,ratEval_C,ratEval_X',ratEval_zero_point]
  calc
    _ = exp(v/2)*(v*(ratEval IA v-(IA.eval 0:ℝ))-
        (ratEval JA v-(JA.eval 0:ℝ))-v*(P.eval 0:ℝ)+(Q.eval 0:ℝ))+
        (exp(v/2)*exp(-v))*(v*ratEval P v-ratEval Q v) := by rw [hx]; ring
    _ = _ := by simp only [ratEval_zero_point]; ring

/-- All fixed lower endpoint contributions lie in the same degree space.
No term from the upper endpoint is included in this background. -/
theorem sampling_lower_background (j : ℕ) (A B : Polynomial ℚ)
    (hA : A.natDegree≤j-1) (hB : B.natDegree≤j-1) :
    ∃ L : ℝ→ℝ,background j L ∧ ∀ z≥1,
      L(log z)=smoothSampling A B z 1 -
        (∑ k ∈ Finset.Icc 1 (2*j),(-1:ℝ)^k*
          normalizedBernoulli k 1*iteratedDeriv (k-1) (smoothSampling A B z) 1) := by
  let G (k : ℕ) (v : ℝ) := ((-1:ℝ)^k*normalizedBernoulli k 1)*
    samplingJetB A B (k-1) v
  have hG (k : ℕ) : background j (G k) := by
    have hdegA := (sampling_mode_pair_degree (1/2) A (k-1)).2.trans (hA.trans (by omega))
    have hdegB := (sampling_mode_pair_degree (-1/2) B (k-1)).2.trans (hB.trans (by omega))
    have hb : background j (samplingJetB A B (k-1)) :=
      rational_modes_background j _ _ hdegA hdegB
    simpa [G] using background_shift_scale j (samplingJetB A B (k-1))
      ((-1:ℝ)^k*normalizedBernoulli k 1) 0 hb
  refine ⟨fun v=>-(∑ k ∈ Finset.Icc 1 (2*j),G k v),
    background_neg (background_finset_sum j _ _ (fun k _=>hG k)),?_⟩
  intro z hz
  have hf : smoothSampling A B z 1=0 := by simp [smoothSampling]
  rw [hf,zero_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [smooth_sampling_iterated_jet A B z (k-1) 1 (by norm_num)]
  simp [G,samplingPullbackJet]

/-- Translate polynomial evaluation via the exact Taylor coefficients.
They are ordinary fixed polynomials in -log u. -/
private theorem polynomial_shift_expansion (p : Polynomial ℝ) (d : ℕ)
    (hp : p.natDegree≤d) (v w : ℝ) :
    p.eval(v-w)=∑ i ∈ Finset.range (d+1),
      (Polynomial.hasseDeriv i p).eval(-w)*v^i := by
  have ht : (Polynomial.taylor (-w) p).eval v=p.eval(v-w) := by
    rw [Polynomial.taylor_apply,Polynomial.eval_comp,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_C]
    congr 1 <;> ring
  rw [←ht,Polynomial.eval_eq_sum_range' (by
    rw [Polynomial.natDegree_taylor]; omega : (Polynomial.taylor (-w) p).natDegree<d+1)]
  simp only [Polynomial.taylor_coeff]

/-- Integrate all coefficients of a shifted logarithmic polynomial before
evaluating at v. The degree bound is preserved exactly and every
coefficient is absolutely integrable on the fixed half-line. -/
theorem integrated_log_polynomial_pair (n : ℕ) (r : ℝ) (hr : r≤ -2)
    (p q : Polynomial ℝ) (d : ℕ) (hp : p.natDegree≤d) (hq : q.natDegree≤d) :
    ∃ P : Polynomial ℝ,P.natDegree≤d ∧ ∀ v : ℝ,
      IntegrableOn (fun u : ℝ=>normalizedBernoulli n u*u^r*
        logPolynomialPair p q v u) (Ioi 1) ∧
      P.eval v=(∫ u in Ioi (1:ℝ),normalizedBernoulli n u*u^r*
        logPolynomialPair p q v u) := by
  let f (i : ℕ) (u : ℝ) := normalizedBernoulli n u*u^r*
    logPolynomialPair (Polynomial.hasseDeriv i p) (Polynomial.hasseDeriv i q) 0 u
  have hi (i : ℕ) : IntegrableOn (f i) (Ioi 1) :=
    weighted_log_polynomial_integrable n r hr _ _
  let P := ∑ i ∈ Finset.range (d+1),Polynomial.monomial i (∫ u in Ioi (1:ℝ),f i u)
  have hP : P.natDegree≤d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    unfold P
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi'
    rw [Polynomial.coeff_monomial,if_neg (by have := Finset.mem_range.mp hi'; omega)]
  refine ⟨P,hP,fun v=>?_⟩
  have he (u : ℝ) : normalizedBernoulli n u*u^r*logPolynomialPair p q v u=
      ∑ i ∈ Finset.range (d+1),f i u*v^i := by
    unfold logPolynomialPair f
    rw [polynomial_shift_expansion p d hp,polynomial_shift_expansion q d hq]
    simp only [zero_sub,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi'
    ring
  have hfunc : (fun u : ℝ=>normalizedBernoulli n u*u^r*logPolynomialPair p q v u)=
      fun u=>∑ i ∈ Finset.range (d+1),f i u*v^i := funext he
  rw [hfunc]
  refine ⟨integrable_finset_sum _ (fun i _=>(hi i).mul_const _),?_⟩
  unfold P
  rw [Polynomial.eval_finsetSum,integral_finsetSum _ (fun i _=>(hi i).mul_const _)]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [Polynomial.eval_monomial,integral_mul_const]

/-- The entire fixed improper remainder is a background, not a small
error. The actual derivative order is 2j, so both modes have integrable
coefficient weights u^(-2j-1) and u^(-2j). -/
theorem sampling_improper_background (j : ℕ) (A B : Polynomial ℚ)
    (hj : 1≤j) (hA : A.natDegree≤j-1) (hB : B.natDegree≤j-1) :
    ∃ R : ℝ→ℝ,background j R ∧ ∀ z≥1,
      IntegrableOn (samplingWeightedJet A B (2*j) z) (Ioi 1) ∧
      R(log z)=(∫ u in Ioi (1:ℝ),samplingWeightedJet A B (2*j) z u) := by
  let n := 2*j
  let p := (samplingModePair (1/2) A n).1.map (algebraMap ℚ ℝ)
  let q := (samplingModePair (1/2) A n).2.map (algebraMap ℚ ℝ)
  let r := (samplingModePair (-1/2) B n).1.map (algebraMap ℚ ℝ)
  let s := (samplingModePair (-1/2) B n).2.map (algebraMap ℚ ℝ)
  have hp : p.natDegree≤j-1 := (Polynomial.natDegree_map_le _ _).trans
    ((sampling_mode_pair_degree (1/2) A n).1.trans hA)
  have hq : q.natDegree≤j-1 := (Polynomial.natDegree_map_le _ _).trans
    ((sampling_mode_pair_degree (1/2) A n).2.trans hA)
  have hr : r.natDegree≤j-1 := (Polynomial.natDegree_map_le _ _).trans
    ((sampling_mode_pair_degree (-1/2) B n).1.trans hB)
  have hs : s.natDegree≤j-1 := (Polynomial.natDegree_map_le _ _).trans
    ((sampling_mode_pair_degree (-1/2) B n).2.trans hB)
  have hn : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by dsimp [n]; omega)
  obtain ⟨P,hP,hp'⟩ := integrated_log_polynomial_pair n (-(n:ℝ)-1)
    (by linarith) p q (j-1) hp hq
  obtain ⟨Q,hQ,hq'⟩ := integrated_log_polynomial_pair n (-(n:ℝ))
    (by linarith) r s (j-1) hr hs
  let R (v : ℝ) := exp(v/2)*P.eval v+exp(-v/2)*Q.eval v
  refine ⟨R,⟨P,Q,by omega,by omega,fun _=>rfl⟩,fun z hz=>?_⟩
  let v := log z
  obtain ⟨hiP,hP'⟩ := hp' v
  obtain ⟨hiQ,hQ'⟩ := hq' v
  let g (u : ℝ) := exp(v/2)*(normalizedBernoulli n u*u^(-(n:ℝ)-1)*
    logPolynomialPair p q v u)+exp(-v/2)*(normalizedBernoulli n u*u^(-(n:ℝ))*
    logPolynomialPair r s v u)
  have hg : IntegrableOn g (Ioi 1) :=
    (hiP.const_mul _).add (hiQ.const_mul _)
  have he : Set.EqOn (samplingWeightedJet A B n z) g (Ioi 1) := by
    intro u hu
    have hu0 : 0<u := zero_lt_one.trans (show 1<u from hu)
    unfold samplingWeightedJet
    rw [smooth_sampling_iterated_jet A B z n u hu0,
      sampling_pullback_jet_two_modes A B n v u hu0]
    change _=g u
    dsimp [g,p,q,r,s]
    ring
  refine ⟨hg.congr_fun he.symm measurableSet_Ioi,?_⟩
  change R v=(∫ u in Ioi (1:ℝ),samplingWeightedJet A B n z u)
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  unfold g R
  rw [integral_add (hiP.const_mul _) (hiQ.const_mul _),
    integral_const_mul,integral_const_mul,←hP',←hQ']

theorem green_sampling_background (j : ℕ) (A B : Polynomial ℚ)
    (hj : 1≤j) (hA : A.natDegree≤j-1) (hB : B.natDegree≤j-1) :
    ∃ (I L R : ℝ→ℝ), background j I ∧ background j L ∧ background j R ∧
      ∀ z≥1,
        I(log z)=(∫ u in (1:ℝ)..z,smoothSampling A B z u) ∧
        L(log z)=smoothSampling A B z 1 -
          (∑ k ∈ Finset.Icc 1 (2*j),(-1:ℝ)^k*
            normalizedBernoulli k 1*iteratedDeriv (k-1) (smoothSampling A B z) 1) ∧
        IntegrableOn (samplingWeightedJet A B (2*j) z) (Ioi 1) ∧
        R(log z)=(∫ u in Ioi (1:ℝ),samplingWeightedJet A B (2*j) z u) := by
  obtain ⟨I,hI,hi⟩ := sampling_integral_background j A B hj hA hB
  obtain ⟨L,hL,hl⟩ := sampling_lower_background j A B hA hB
  obtain ⟨R,hR,hr⟩ := sampling_improper_background j A B hj hA hB
  exact ⟨I,L,R,hI,hL,hR,fun z hz=>⟨hi z hz,hl z hz,hr z hz⟩⟩

end Zeta23.Step4Compression.Native.S5
