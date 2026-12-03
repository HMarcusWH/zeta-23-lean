import Zeta23.Step4Compression.Native.S5.SamplingBackground

noncomputable section
open Real Set Filter MeasureTheory Polynomial Finset
open scoped BigOperators Topology
namespace Zeta23.Step4Compression.Native.S5

private theorem smooth_sampling_jet_hasDerivAt (A B : Polynomial ℚ) (z u : ℝ)
    (n : ℕ) (hu : 0<u) :
    HasDerivAt (iteratedDeriv n (smoothSampling A B z))
      (iteratedDeriv (n+1) (smoothSampling A B z) u) u := by
  have he : iteratedDeriv n (smoothSampling A B z) =ᶠ[𝓝 u]
      samplingPullbackJet A B n (log z) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact smooth_sampling_iterated_jet A B z n x hx
  rw [smooth_sampling_iterated_jet A B z (n+1) u hu]
  exact he.hasDerivAt_iff.mpr (sampling_pullback_jet_derivative A B n (log z) u hu)

/-- Every term of the finite sum lies on the actual causal positive
branch, including the inclusive integer endpoint. -/
theorem green_sampling_eq_smooth_sum (j : ℕ) (A B : Polynomial ℚ) (z : ℝ)
    (hz : 1≤z) (hgreen : ∀ s≥0,green j s=smoothGreenBranch A B s) :
    greenSampling j z=∑ k ∈ Finset.Icc 1 (Nat.floor z),smoothSampling A B z k := by
  unfold greenSampling smoothSampling
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : 0<k := by have := (Finset.mem_Icc.mp hk).1; omega
  have hkz : (k:ℝ)≤z := (Nat.le_floor_iff' hk0.ne').mp (Finset.mem_Icc.mp hk).2
  have hlog := Real.log_le_log (by exact_mod_cast hk0 : 0<(k:ℝ)) hkz
  rw [hgreen _ (sub_nonneg.mpr hlog)]

/-- Exact all-order Euler--Maclaurin assembly. The fixed lower endpoint,
ordinary integral and complete improper correction all belong to V_j.
Only the final upper derivative and actual tail are charged as error. -/
theorem green_sampling_em (j : ℕ) (hj : 1≤j) :
    ∃ p q : Polynomial ℝ,p.natDegree≤j+1 ∧ q.natDegree≤j+1 ∧
      ∃ C : ℝ,0≤C ∧ ∀ z≥1,
        |greenSampling j z-(exp (log z/2)*p.eval (log z)+
          exp (-log z/2)*q.eval (log z))|≤C*(1+log z)*z^(1/2-2*(j:ℝ)) := by
  obtain ⟨A,B,hA,hB,hgreen,hjets⟩ := green_sampling_endpoint_bound j hj
  obtain ⟨I,L,R,hI,hL,hR,hbg⟩ := green_sampling_background j A B hj hA hB
  obtain ⟨C,hC,hTail⟩ := green_sampling_tail_bound j A B hj hA hB
    (fun z hz=>(hjets z hz).2.2.2)
  let H (v : ℝ) := I v+L v-R v
  obtain ⟨p,q,hp,hq,hH⟩ := background_sub (background_add hI hL) hR
  refine ⟨p,q,hp,hq,C,hC,fun z hz=>?_⟩
  have hz0 : 0<z := by linarith
  let n := 2*j
  have hn : 1≤n := by dsimp [n]; omega
  let F (k : ℕ) := iteratedDeriv k (smoothSampling A B z)
  have hc : ∀ k≤n,ContinuousOn (F k) (Icc 1 z) := by
    intro k hk u hu
    exact (smooth_sampling_jet_hasDerivAt A B z u k
      (zero_lt_one.trans_le hu.1)).continuousAt.continuousWithinAt
  have hd : ∀ k<n,∀ u∈Ioo 1 z,HasDerivAt (F k) (F (k+1) u) u := by
    intro k hk u hu
    exact smooth_sampling_jet_hasDerivAt A B z u k (zero_lt_one.trans hu.1)
  have hem := em_real_endpoint n z F hn hz hc hd
  simp only [F,iteratedDeriv_zero] at hem
  rw [←green_sampling_eq_smooth_sum j A B z hz hgreen] at hem
  obtain ⟨hIz,hLz,hRi,hRz⟩ := hbg z hz
  obtain ⟨hTi,hTz⟩ := hTail z hz
  have hsign : (-1:ℝ)^n=1 := by dsimp [n]; rw [pow_mul]; norm_num
  have hsign' : (-1:ℝ)^(n+1)= -1 := by rw [pow_succ,hsign]; ring
  have htop : (∑ k ∈ Finset.Icc 1 n,(-1:ℝ)^k*
      (normalizedBernoulli k z*F (k-1) z))=
        normalizedBernoulli n z*F (n-1) z := by
    rw [Finset.sum_eq_single n]
    · rw [hsign,one_mul]
    · intro k hk hkn
      have hk' : k-1≤2*j-2 := by
        obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
        dsimp [n] at hkn hk2
        omega
      change (-1:ℝ)^k*(normalizedBernoulli k z*
        iteratedDeriv (k-1) (smoothSampling A B z) z)=0
      rw [(hjets z hz).2.1 _ hk']
      ring
    · intro h
      exact False.elim (h (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩))
  have hsplit : (∑ k ∈ Finset.Icc 1 n,(-1:ℝ)^k*
      (normalizedBernoulli k z*F (k-1) z-normalizedBernoulli k 1*F (k-1) 1))=
      normalizedBernoulli n z*F (n-1) z-
        (∑ k ∈ Finset.Icc 1 n,(-1:ℝ)^k*normalizedBernoulli k 1*F (k-1) 1) := by
    calc
      _ = ∑ k ∈ Finset.Icc 1 n,((-1:ℝ)^k*(normalizedBernoulli k z*F (k-1) z)-
          (-1:ℝ)^k*normalizedBernoulli k 1*F (k-1) 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,htop]
  have hInt := intervalIntegral.integral_interval_add_Ioi hRi hTi
  change (∫ u in (1:ℝ)..z,normalizedBernoulli n u*F n u)+
      (∫ u in Ioi z,samplingWeightedJet A B n z u)=
        ∫ u in Ioi (1:ℝ),samplingWeightedJet A B n z u at hInt
  change greenSampling j z=(∫ u in (1:ℝ)..z,smoothSampling A B z u)+
      smoothSampling A B z 1+
        (∑ k ∈ Finset.Icc 1 n,(-1:ℝ)^k*
          (normalizedBernoulli k z*F (k-1) z-normalizedBernoulli k 1*F (k-1) 1))+
        (-1:ℝ)^(n+1)*(∫ u in (1:ℝ)..z,normalizedBernoulli n u*F n u) at hem
  rw [hsplit,hsign',neg_one_mul,←hIz] at hem
  change L (log z)=smoothSampling A B z 1 -
    (∑ k ∈ Finset.Icc 1 n,(-1:ℝ)^k*normalizedBernoulli k 1*F (k-1) 1) at hLz
  have hres : greenSampling j z-H (log z)=normalizedBernoulli n z*F (n-1) z+
      (∫ u in Ioi z,samplingWeightedJet A B n z u) := by
    dsimp only [H]
    linarith only [hem,hLz,hRz,hInt]
  have hH' : H (log z)=exp (log z/2)*p.eval (log z)+exp (-log z/2)*q.eval (log z) :=
    hH (log z)
  rw [←hH',hres]
  calc
    _ ≤ |normalizedBernoulli n z*F (n-1) z|+
        |∫ u in Ioi z,samplingWeightedJet A B n z u| := abs_add_le _ _
    _ ≤ |normalizedBernoulli n z*F (n-1) z|+
        (∫ u in Ioi z,|samplingWeightedJet A B n z u|) := by
      apply add_le_add (le_refl _)
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (samplingWeightedJet A B n z)
          (μ:=volume.restrict (Ioi z)))
    _ ≤ _ := hTz

theorem green_sampling_em_predicate (j : ℕ) (hj : 1≤j) : GreenSamplingEM j := by
  obtain ⟨p,q,hp,hq,C,hC,h⟩ := green_sampling_em j hj
  exact ⟨fun t=>exp (t/2)*p.eval t+exp (-t/2)*q.eval t,C,
    ⟨p,q,hp,hq,fun _=>rfl⟩,hC,h⟩

end Zeta23.Step4Compression.Native.S5
