import Zeta23.Step4Compression.Native.S5.SamplingJets
import Zeta23.Step4Compression.Native.S5.RealEndpointEM
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Polynomial.Eval.Degree

noncomputable section
open Real Set Filter MeasureTheory Polynomial Finset
open scoped BigOperators Topology
namespace Zeta23.Step4Compression.Native.S5

/-- Elementary all-real polynomial bound, with constants taken from
the finite coefficient list, not from a horizon. -/
theorem polynomial_eval_abs_bound (p : Polynomial ℝ) (d : ℕ)
    (hd : p.natDegree≤d) :
    ∃ C : ℝ,0≤C ∧ ∀ x : ℝ,|p.eval x|≤C*(1+|x|)^d := by
  let C := ∑ k ∈ Finset.range (d+1),|p.coeff k|
  refine ⟨C,Finset.sum_nonneg (fun _ _=>abs_nonneg _),fun x=>?_⟩
  rw [Polynomial.eval_eq_sum_range' (by omega : p.natDegree<d+1)]
  calc
    _ ≤ ∑ k ∈ Finset.range (d+1),|p.coeff k*x^k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (d+1),|p.coeff k| * (1+|x|)^d := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul,abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hk' : k≤d := by have := Finset.mem_range.mp hk; omega
      exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith : |x|≤1+|x|) k).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg x] : 1≤1+|x|) hk')
    _ = _ := by rw [←Finset.sum_mul]

/-- A fixed logarithmic power is dominated on the entire positive
half-line u>=1 by a constant times sqrt u. The exponent is paid
before u is chosen. -/
theorem one_add_log_pow_le_half_rpow (d : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ u≥1,(1+log u)^d≤C*u^(1/2:ℝ) := by
  let c : ℝ := 2*((d:ℝ)+1)
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨(1+c)^d,by positivity,fun u hu=>?_⟩
  have hu0 : 0<u := by linarith
  have hlog := Real.log_nonneg hu
  have he : exp (log u/c)=u^(1/c:ℝ) := by
    rw [Real.rpow_def_of_pos hu0]
    congr 1 <;> ring
  have hp : 1≤u^(1/c:ℝ) := by
    rw [←Real.rpow_zero u]
    exact Real.rpow_le_rpow_of_exponent_le hu (by positivity)
  have hlog' : log u≤c*u^(1/c:ℝ) := by
    have hh := Real.add_one_le_exp (log u/c)
    rw [he] at hh
    have hm := mul_le_mul_of_nonneg_right hh hc.le
    have hx : (log u/c)*c=log u := div_mul_cancel₀ _ hc.ne'
    nlinarith only [hm,hx,hc]
  have hb : 1+log u≤(1+c)*u^(1/c:ℝ) := by
    linarith only [hp,hlog']
  calc
    _ ≤ ((1+c)*u^(1/c:ℝ))^d := pow_le_pow_left₀ (by linarith) hb _
    _ = (1+c)^d*u^((1/c)*(d:ℝ)) := by
      rw [mul_pow,Real.rpow_mul hu0.le,Real.rpow_natCast]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hu
      have hh : (1/c)*(d:ℝ)=(d:ℝ)/c := by ring
      rw [hh]
      apply (div_le_iff₀ hc).mpr
      dsimp [c]
      linarith

theorem normalized_bernoulli_measurable (n : ℕ) :
    Measurable (normalizedBernoulli n) := by
  unfold normalizedBernoulli
  exact (((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).continuous.measurable.comp
    measurable_fract).div measurable_const

/-- The periodic Bernoulli weight is uniformly bounded, including its
right-value seam at integers. -/
theorem normalized_bernoulli_uniform_bound (n : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ u : ℝ,|normalizedBernoulli n u|≤C := by
  let p := (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)
  obtain ⟨C,hC,h⟩ := polynomial_eval_abs_bound p p.natDegree le_rfl
  let D := C*2^p.natDegree/(n.factorial:ℝ)
  refine ⟨D,by positivity,fun u=>?_⟩
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  have hb : |Int.fract u|≤1 := by rw [abs_of_nonneg h0]; exact h1.le
  unfold normalizedBernoulli
  rw [abs_div,abs_of_nonneg (by positivity : 0≤(n.factorial:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (h (Int.fract u)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)

def logPolynomialPair (p q : Polynomial ℝ) (v u : ℝ) : ℝ :=
  log u*p.eval (v-log u)+q.eval (v-log u)

theorem log_polynomial_pair_bound (p q : Polynomial ℝ) (d : ℕ)
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) :
    ∃ C : ℝ,0≤C ∧ ∀ z u : ℝ,1≤z→z≤u→
      |logPolynomialPair p q (log z) u|≤
        C*(1+log z)*(1+log (u/z))^(d+1) := by
  obtain ⟨Cp,hCp,hp'⟩ := polynomial_eval_abs_bound p d hp
  obtain ⟨Cq,hCq,hq'⟩ := polynomial_eval_abs_bound q d hq
  refine ⟨Cp+Cq,by positivity,fun z u hz hzu=>?_⟩
  have hz0 : 0<z := by linarith
  have hu0 : 0<u := hz0.trans_le hzu
  let w := log (u/z)
  have hw : w=log u-log z := Real.log_div hu0.ne' hz0.ne'
  have hw0 : 0≤w := Real.log_nonneg ((le_div_iff₀ hz0).mpr (by simpa using hzu))
  have hzlog : 0≤log z := Real.log_nonneg hz
  have hulog : 0≤log u := Real.log_nonneg (hz.trans hzu)
  have habs : |log z - log u| = w := by
    rw [abs_of_nonpos (by linarith only [hw, hw0]), hw]
    ring
  have hp'' := hp' (log z-log u)
  have hq'' := hq' (log z-log u)
  rw [habs] at hp'' hq''
  have hL : log u≤(1+log z)*(1+w) := by nlinarith only [hw,hw0,hzlog,mul_nonneg hzlog hw0]
  have hD : 0≤(1+w)^d := by positivity
  have hD' : (1+w)^d≤(1+w)^(d+1) := by
    rw [pow_succ]
    nlinarith only [mul_nonneg hD hw0]
  have hQprice : Cq*(1+w)^d≤Cq*(1+log z)*(1+w)^(d+1) := by
    calc
      _ ≤ Cq*(1+w)^(d+1) := mul_le_mul_of_nonneg_left hD' hCq
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [mul_nonneg hCq hzlog]
  unfold logPolynomialPair
  calc
    _ ≤ |log u*p.eval (log z-log u)|+|q.eval (log z-log u)| := abs_add_le _ _
    _ ≤ log u*(Cp*(1+w)^d)+Cq*(1+w)^d := by
      rw [abs_mul,abs_of_nonneg hulog]
      exact add_le_add (mul_le_mul_of_nonneg_left hp'' hulog) hq''
    _ ≤ ((1+log z)*(1+w))*(Cp*(1+w)^d)+Cq*(1+log z)*(1+w)^(d+1) :=
      add_le_add (mul_le_mul_of_nonneg_right hL (by positivity)) hQprice
    _ = _ := by rw [pow_succ]; ring

/-- Split the actual n-th derivative into two exponential modes in log z.
This exact formula is used both for the fixed improper coefficients
and the tail. -/
theorem sampling_pullback_jet_two_modes (A B : Polynomial ℚ) (n : ℕ)
    (v u : ℝ) (hu : 0<u) :
    samplingPullbackJet A B n v u=
      exp (v/2)*u^(-(n:ℝ)-1)*
        logPolynomialPair ((samplingModePair (1/2) A n).1.map (algebraMap ℚ ℝ))
          ((samplingModePair (1/2) A n).2.map (algebraMap ℚ ℝ)) v u+
      exp (-v/2)*u^(-(n:ℝ))*
        logPolynomialPair ((samplingModePair (-1/2) B n).1.map (algebraMap ℚ ℝ))
          ((samplingModePair (-1/2) B n).2.map (algebraMap ℚ ℝ)) v u := by
  have hp : u^(-(n:ℝ)-1/2)*exp ((v-log u)/2)=exp (v/2)*u^(-(n:ℝ)-1) := by
    rw [Real.rpow_def_of_pos hu,Real.rpow_def_of_pos hu,←Real.exp_add,←Real.exp_add]
    congr 1 <;> ring
  have hm : u^(-(n:ℝ)-1/2)*exp (-(v-log u)/2)=exp (-v/2)*u^(-(n:ℝ)) := by
    rw [Real.rpow_def_of_pos hu,Real.rpow_def_of_pos hu,←Real.exp_add,←Real.exp_add]
    congr 1 <;> ring
  unfold samplingPullbackJet samplingJetA samplingJetB smoothGreenBranch logPolynomialPair ratEval
  calc
    _ = (u^(-(n:ℝ)-1/2)*exp ((v-log u)/2))*
        (log u*((samplingModePair (1/2) A n).1.map (algebraMap ℚ ℝ)).eval (v-log u)+
          ((samplingModePair (1/2) A n).2.map (algebraMap ℚ ℝ)).eval (v-log u))+
      (u^(-(n:ℝ)-1/2)*exp (-(v-log u)/2))*
        (log u*((samplingModePair (-1/2) B n).1.map (algebraMap ℚ ℝ)).eval (v-log u)+
          ((samplingModePair (-1/2) B n).2.map (algebraMap ℚ ℝ)).eval (v-log u)) := by ring
    _ = _ := by rw [hp,hm]

/-- Fixed improper coefficients are integrable even at the lowest
permitted derivative order 2. A half power pays every fixed log power. -/
theorem weighted_log_polynomial_integrable (n : ℕ) (r : ℝ)
    (hr : r≤ -2) (p q : Polynomial ℝ) :
    IntegrableOn (fun u : ℝ=>normalizedBernoulli n u*u^r*
      logPolynomialPair p q 0 u) (Ioi 1) := by
  let d := max p.natDegree q.natDegree
  obtain ⟨C,hC,hbound⟩ := log_polynomial_pair_bound p q d
    (le_max_left _ _) (le_max_right _ _)
  obtain ⟨D,hD,hpow⟩ := one_add_log_pow_le_half_rpow (d+1)
  obtain ⟨K,hK,hbern⟩ := normalized_bernoulli_uniform_bound n
  let G (u : ℝ) := K*C*D*u^(r+1/2)
  have hG : IntegrableOn G (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : r+1/2< -1) (by norm_num : (0:ℝ)<1)).const_mul _
  have hc : ContinuousOn (fun u : ℝ=>u^r*logPolynomialPair p q 0 u) (Ioi 1) := by
    intro u hu
    have hu0 : 0<u := zero_lt_one.trans (show 1<u from hu)
    have hlog := (Real.continuousAt_log hu0.ne')
    have hP : ContinuousAt (fun x : ℝ=>p.eval (0-log x)) u :=
      p.continuous.continuousAt.comp (continuousAt_const.sub hlog)
    have hQ : ContinuousAt (fun x : ℝ=>q.eval (0-log x)) u :=
      q.continuous.continuousAt.comp (continuousAt_const.sub hlog)
    exact ((Real.continuousAt_rpow_const u r (Or.inl hu0.ne')).mul
      ((hlog.mul hP).add hQ)).continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ=>normalizedBernoulli n u*(u^r*logPolynomialPair p q 0 u))
      (volume.restrict (Ioi 1)) :=
    (normalized_bernoulli_measurable n).aestronglyMeasurable.mul
      (hc.aemeasurable measurableSet_Ioi).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun u : ℝ=>normalizedBernoulli n u*u^r*logPolynomialPair p q 0 u)
      (volume.restrict (Ioi 1)) := by simpa only [mul_assoc] using hmeas
  apply hG.mono' hmeas'
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  apply Eventually.of_forall
  intro u hu
  have hu1 : 1≤u := le_of_lt hu
  have hu0 : 0<u := zero_lt_one.trans_le hu1
  have h := hbound 1 u le_rfl hu1
  simp only [Real.log_one, add_zero, mul_one, div_one] at h
  have hpoly := h.trans (mul_le_mul_of_nonneg_left (hpow u hu1) hC)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu0.le r)]
  calc
    _ ≤ K*u^r*(C*(D*u^(1/2:ℝ))) := mul_le_mul
      (mul_le_mul_of_nonneg_right (hbern u) (Real.rpow_nonneg hu0.le _))
      hpoly (abs_nonneg _) (by positivity)
    _ = G u := by dsimp [G]; rw [Real.rpow_add hu0]; ring

def samplingWeightedJet (A B : Polynomial ℚ) (n : ℕ) (z u : ℝ) : ℝ :=
  normalizedBernoulli n u * iteratedDeriv n (smoothSampling A B z) u

/-- Tail bound for every n>=2, with no derivative of a periodic seam.
For u>=z, the two modes are bounded by the slower u^(-n) mode;
the fixed log power costs (u/z)^(1/2). -/
theorem sampling_weighted_tail_integral (A B : Polynomial ℚ) (n : ℕ) (hn : 2≤n) :
    ∃ C : ℝ,0≤C ∧ ∀ z≥1,
      IntegrableOn (samplingWeightedJet A B n z) (Ioi z) ∧
      (∫ u in Ioi z,|samplingWeightedJet A B n z u|)≤
        C*(1+log z)*z^(1/2-(n:ℝ)) := by
  let p := (samplingModePair (1/2) A n).1.map (algebraMap ℚ ℝ)
  let q := (samplingModePair (1/2) A n).2.map (algebraMap ℚ ℝ)
  let r := (samplingModePair (-1/2) B n).1.map (algebraMap ℚ ℝ)
  let s := (samplingModePair (-1/2) B n).2.map (algebraMap ℚ ℝ)
  let d := max (max p.natDegree q.natDegree) (max r.natDegree s.natDegree)
  obtain ⟨Cp,hCp,hp⟩ := log_polynomial_pair_bound p q d
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Cr,hCr,hr⟩ := log_polynomial_pair_bound r s d
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨D,hD,hpow⟩ := one_add_log_pow_le_half_rpow (d+1)
  obtain ⟨K,hK,hbern⟩ := normalized_bernoulli_uniform_bound n
  let C₀ := K*(Cp+Cr)*D
  have hC₀ : 0≤C₀ := by positivity
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  let den : ℝ := (n:ℝ)-3/2
  have hden : 0<den := by dsimp [den]; linarith
  refine ⟨C₀/den,by positivity,fun z hz=>?_⟩
  have hz0 : 0<z := by linarith
  let G (u : ℝ) := C₀*(1+log z)*z⁻¹*u^(1/2-(n:ℝ))
  have hGi : IntegrableOn G (Ioi z) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : 1/2-(n:ℝ)< -1) hz0).const_mul _
  have hpoint (u : ℝ) (hu : u∈Ioi z) :
      |samplingWeightedJet A B n z u|≤G u := by
    have hzu : z≤u := le_of_lt hu
    have hu0 : 0<u := hz0.trans_le hzu
    have huv : 1≤u/z := (le_div_iff₀ hz0).mpr (by simpa using hzu)
    let w := log (u/z)
    let P := (1+log z)*(1+w)^(d+1)
    have hP : 0 ≤ P :=
      mul_nonneg (by linarith [Real.log_nonneg hz])
        (pow_nonneg (by linarith [Real.log_nonneg huv]) _)
    have h₁ : |logPolynomialPair p q (log z) u| ≤ Cp * P := by
      simpa only [P, w, mul_assoc] using hp z u hz hzu
    have h₂ : |logPolynomialPair r s (log z) u| ≤ Cr * P := by
      simpa only [P, w, mul_assoc] using hr z u hz hzu
    have hplus : exp (log z/2)*u^(-(n:ℝ)-1)≤
        exp (-log z/2)*u^(-(n:ℝ)) := by
      have he : exp (log z/2)*u^(-(n:ℝ)-1)=
          (exp (-log z/2)*u^(-(n:ℝ)))*(z/u) := by
        rw [Real.rpow_sub_one hu0.ne']
        have h : exp (-log z / 2) * z = exp (log z / 2) := by
          calc
            _ = exp (-log z / 2) * exp (log z) := by rw [Real.exp_log hz0]
            _ = _ := by rw [←Real.exp_add]; congr 1 <;> ring
        calc
          _ = exp (log z/2)*u^(-(n:ℝ))/u := by ring
          _ = _ := by rw [←h]; ring
      rw [he]
      exact mul_le_of_le_one_right (by positivity) ((div_le_iff₀ hu0).mpr (by simpa using hzu))
    have hweight : exp (-log z/2)*u^(-(n:ℝ))*((u/z)^(1/2:ℝ))=
        z⁻¹*u^(1/2-(n:ℝ)) := by
      have hzhalf : exp (-log z/2)=z^(-1/2:ℝ) := by
        rw [Real.rpow_def_of_pos hz0]; congr 1 <;> ring
      rw [hzhalf, Real.div_rpow hu0.le hz0.le,
        div_eq_mul_inv (u ^ (1 / 2 : ℝ)) (z ^ (1 / 2 : ℝ)), ←Real.rpow_neg hz0.le,
        show -(1 / 2 : ℝ) = -1 / 2 by ring]
      calc
        _ = (z^(-1/2:ℝ)*z^(-1/2:ℝ))*(u^(1/2:ℝ)*u^(-(n:ℝ))) := by ring
        _ = _ := by rw [←Real.rpow_add hz0,←Real.rpow_add hu0,
          show (-1/2:ℝ)+(-1/2) = -1 by ring,Real.rpow_neg_one]; congr 2 <;> ring
    have hjet : |iteratedDeriv n (smoothSampling A B z) u|≤
        exp (-log z/2)*u^(-(n:ℝ))*((Cp+Cr)*P) := by
      rw [smooth_sampling_iterated_jet A B z n u hu0,
        sampling_pullback_jet_two_modes A B n (log z) u hu0]
      change |exp (log z/2)*u^(-(n:ℝ)-1)*logPolynomialPair p q (log z) u+
        exp (-log z/2)*u^(-(n:ℝ))*logPolynomialPair r s (log z) u|≤_
      calc
        _ ≤ |exp (log z/2)*u^(-(n:ℝ)-1)*logPolynomialPair p q (log z) u|+
          |exp (-log z/2)*u^(-(n:ℝ))*logPolynomialPair r s (log z) u| := abs_add_le _ _
        _ ≤ (exp (-log z/2)*u^(-(n:ℝ)))*(Cp*P)+
          (exp (-log z/2)*u^(-(n:ℝ)))*(Cr*P) := by
          simp only [abs_mul, abs_of_nonneg (Real.exp_nonneg _),
            abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
          exact add_le_add (mul_le_mul hplus h₁ (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left h₂ (by positivity))
        _ = _ := by ring
    have hpoly : P≤(1+log z)*(D*(u/z)^(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (hpow (u/z) huv) (by linarith [Real.log_nonneg hz])
    unfold samplingWeightedJet
    rw [abs_mul]
    calc
      _ ≤ K*(exp (-log z/2)*u^(-(n:ℝ))*((Cp+Cr)*P)) :=
        mul_le_mul (hbern u) hjet (abs_nonneg _) hK
      _ ≤ K*(exp (-log z/2)*u^(-(n:ℝ))*((Cp+Cr)*((1+log z)*(D*(u/z)^(1/2:ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity)) hK
      _ = G u := by
        dsimp [G,C₀]
        calc
          _ = K*(Cp+Cr)*D*(1+log z)*
              (exp (-log z/2)*u^(-(n:ℝ))*((u/z)^(1/2:ℝ))) := by ring
          _ = _ := by rw [hweight]; ring
  have hcont : ContinuousOn (iteratedDeriv n (smoothSampling A B z)) (Ioi z) := by
    refine ContinuousOn.congr (s := Set.Ioi z) ?_ (fun u hu =>
      smooth_sampling_iterated_jet A B z n u (hz0.trans hu))
    intro u hu
    have hu0 := hz0.trans (show z<u from hu)
    have hl := Real.continuousAt_log hu0.ne'
    have hw : ContinuousAt (fun x : ℝ => log z - log x) u := continuousAt_const.sub hl
    have hA := (sampling_jetA_smooth A B n).continuous.continuousAt.comp hw
    have hB := (sampling_jetB_smooth A B n).continuous.continuousAt.comp hw
    exact ((Real.continuousAt_rpow_const u _ (Or.inl hu0.ne')).mul
      ((hl.mul hA).add hB)).continuousWithinAt
  have hm : AEStronglyMeasurable (samplingWeightedJet A B n z) (volume.restrict (Ioi z)) :=
    (normalized_bernoulli_measurable n).aestronglyMeasurable.mul
      (hcont.aemeasurable measurableSet_Ioi).aestronglyMeasurable
  have hi : IntegrableOn (samplingWeightedJet A B n z) (Ioi z) :=
    hGi.mono' hm ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall (fun u hu=>by simpa only [Real.norm_eq_abs] using hpoint u hu)))
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ u in Ioi z,G u := setIntegral_mono_on hi.abs hGi measurableSet_Ioi hpoint
    _ = _ := by
      dsimp [G,den]
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : 1/2-(n:ℝ)< -1) hz0]
      have hp : z⁻¹*z^(1/2-(n:ℝ)+1)=z^(1/2-(n:ℝ)) := by
        rw [Real.rpow_add_one hz0.ne']; field_simp [hz0.ne']
      have hq : -z ^ (1 / 2 - (n:ℝ) + 1) / (1 / 2 - (n:ℝ) + 1) =
          z ^ (1 / 2 - (n:ℝ) + 1) / ((n:ℝ) - 3 / 2) := by
        rw [neg_div, ←div_neg]
        congr 1 <;> ring
      rw [hq]
      calc
        _ = C₀/((n:ℝ)-3/2)*(1+log z)*
          (z⁻¹*z^(1/2-(n:ℝ)+1)) := by ring
        _ = _ := by rw [hp]

/-- S5.05e: actual absolute tail plus the last top-endpoint derivative.
The exact endpoint bound is the one proved by the sampling jet chain. -/
theorem green_sampling_tail_bound (j : ℕ) (A B : Polynomial ℚ)
    (hj : 1≤j) (_hA : A.natDegree≤j-1) (_hB : B.natDegree≤j-1)
    (hend : ∀ z≥1,|iteratedDeriv (2*j-1) (smoothSampling A B z) z|≤
      (1+log z)*z^(1/2-2*(j:ℝ))) :
    ∃ C : ℝ,0≤C ∧ ∀ z≥1,
      IntegrableOn (samplingWeightedJet A B (2*j) z) (Ioi z) ∧
      |normalizedBernoulli (2*j) z*iteratedDeriv (2*j-1) (smoothSampling A B z) z|+
      (∫ u in Ioi z,|samplingWeightedJet A B (2*j) z u|)≤
        C*(1+log z)*z^(1/2-2*(j:ℝ)) := by
  obtain ⟨K,hK,hbern⟩ := normalized_bernoulli_uniform_bound (2*j)
  obtain ⟨C,hC,h⟩ := sampling_weighted_tail_integral A B (2*j) (by omega)
  refine ⟨K+C,by positivity,fun z hz=>?_⟩
  obtain ⟨hi,hint⟩ := h z hz
  refine ⟨hi,?_⟩
  push_cast at hint
  rw [abs_mul]
  have htop := mul_le_mul (hbern z) (hend z hz) (abs_nonneg _) hK
  calc
    _ ≤ K*((1+log z)*z^(1/2-2*(j:ℝ)))+
        C*(1+log z)*z^(1/2-2*(j:ℝ)) := add_le_add htop hint
    _ = _ := by ring

end Zeta23.Step4Compression.Native.S5
