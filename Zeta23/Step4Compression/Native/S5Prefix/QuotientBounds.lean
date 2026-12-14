import Zeta23.Step4Compression.Native.S5Prefix.ActualCofactors

noncomputable section
open Real Set MeasureTheory Finset
open scoped BigOperators ArithmeticFunction.Moebius
open Zeta23.Step4Compression.Native.S5
namespace Zeta23.Step4Compression.Native.S5Prefix

theorem normalized_prefix_nonneg (α X : ℝ) (k : ℕ) :
    0≤normalizedPrefix α X k :=
  div_nonneg (prefix_max_nonneg α X k) (sqrt_nonneg _)

/-- Genuine finite history on the window, using the same fixed cofactor
cutoff and causal zero for every added term. -/
theorem long_mobius_fixed_cofactors (j : ℕ) (α X t : ℝ)
    (hX : 0<X) (ht : t≤log X) :
    longMobius j α X t =
      ∑ k ∈ Finset.Icc 2 (cofactorCutoff α X), (log k/sqrt k)*
        ∑ m ∈ Finset.Icc (Nat.floor (lowerCutoff α X k)+1) (Nat.floor (X/k)),
          (ArithmeticFunction.moebius m:ℝ)*(green j (t-log ((m*k:ℕ):ℝ))/sqrt m) := by
  rw [long_mobius_cofactor_reindex j α X t hX ht]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  have hk0 : 0<(k:ℝ) := by
    exact_mod_cast (show 0<k by have := (Finset.mem_Icc.mp hk).1; omega)
  have he : exp t≤X := by simpa [Real.exp_log hX] using Real.exp_le_exp.mpr ht
  apply Finset.sum_subset
  · intro m hm
    have hh := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨hh.1,hh.2.trans (Nat.floor_mono
      (div_le_div_of_nonneg_right he hk0.le))⟩
  · intro m hm hnot
    have hh := Finset.mem_Icc.mp hm
    have hm0 : 0 < m := by omega
    have hlt : exp t/k<(m:ℝ) := by
      by_contra! h
      exact hnot (Finset.mem_Icc.mpr ⟨hh.1,(Nat.le_floor_iff' hm0.ne').mpr h⟩)
    have hprod : exp t<((m*k:ℕ):ℝ) := by
      simpa [Nat.cast_mul] using (div_lt_iff₀ hk0).mp hlt
    have hlog := Real.log_lt_log (exp_pos _) hprod
    rw [Real.log_exp] at hlog
    rw [green_zero_of_neg j _ (sub_neg.mpr hlog), zero_div, mul_zero]

theorem long_mobius_continuous_on (j : ℕ) (α X : ℝ) (hj : 1≤j) (hX : 0<X) :
    ContinuousOn (longMobius j α X) (Iic (log X)) := by
  classical
  have hg := (causal_green_nonneg_monotone j hj).1
  let f (k m : ℕ) (t : ℝ) : ℝ :=
    (ArithmeticFunction.moebius m:ℝ)*(green j (t-log ((m*k:ℕ):ℝ))/sqrt m)
  have hf (k m : ℕ) : Continuous (f k m) :=
    continuous_const.mul ((hg.comp (continuous_id.sub continuous_const)).div_const _)
  let g (t : ℝ) : ℝ :=
    ∑ k ∈ Finset.Icc 2 (cofactorCutoff α X),(log k/sqrt k)*
      ∑ m ∈ Finset.Icc (Nat.floor (lowerCutoff α X k)+1) (Nat.floor (X/k)), f k m t
  have hc : Continuous g := continuous_finset_sum _ (fun k _=>
    continuous_const.mul (continuous_finset_sum _ (fun m _=>hf k m)))
  exact hc.continuousOn.congr (fun t ht=>long_mobius_fixed_cofactors j α X t hX ht)

theorem log_first_scale_le (X : ℝ) (hX : admissibleX X) :
    log (firstScale X)≤log X := by
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hT := Real.log_le_log (exp_pos (4:ℝ)) hX.1
  rw [Real.log_exp] at hT
  have hA0 : 0<firstScale X := by linarith [hX.2]
  apply Real.log_le_log hA0
  unfold firstScale
  apply (div_le_iff₀ (by positivity : 0<(log X)^2)).mpr
  have hs : 1≤(log X)^2 := by nlinarith
  simpa using mul_le_mul_of_nonneg_left hs hX0.le

/-- Integrate a uniform pointwise majorant on the original local interval.
The zero background is admissible; the cost is a true finite integral. -/
theorem long_quotient_of_uniform_bound (j : ℕ) (α X C : ℝ)
    (hj : 1≤j) (hX : admissibleX X)
    (h : ∀ t∈Set.Icc (log (firstScale X)) (log X), |longMobius j α X t|≤C) :
    longQuotient j α X≤(log X-log (firstScale X))*C := by
  let U := log (firstScale X)
  let T := log X
  have hUT : U≤T := log_first_scale_le X hX
  have hc := (long_mobius_continuous_on j α X hj ((Real.exp_pos _).trans_le hX.1)).mono
    (show Set.Icc U T ⊆ Set.Iic T from fun _ ht=>ht.2)
  have hi : IntegrableOn (fun t => |longMobius j α X t|) (Set.Icc U T) volume :=
    hc.abs.integrableOn_compact isCompact_Icc
  have hcost := (quotient_l1_nonneg_and_approx j X (longMobius j α X)).2.1 _
    (background_zero j)
  change longQuotient j α X≤(T-U)*C
  calc
    _ ≤ ∫ t in Set.Icc U T, |longMobius j α X t| := by
      simpa [longQuotient,U,T] using hcost
    _ ≤ ∫ t in Set.Icc U T, C := by
      apply setIntegral_mono_on hi (integrableOn_const
        isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
      exact h
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hUT,
        intervalIntegral.integral_const,smul_eq_mul]

theorem finite_real_cauchy (s : Finset ℕ) (f g : ℕ→ℝ) :
    ∑ i ∈ s,f i*g i ≤ sqrt (∑ i ∈ s,(f i)^2)*sqrt (∑ i ∈ s,(g i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hF : 0≤∑ i ∈ s,(f i)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hG : 0≤∑ i ∈ s,(g i)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have he : (sqrt (∑ i ∈ s,(f i)^2)*sqrt (∑ i ∈ s,(g i)^2))^2 =
      (∑ i ∈ s,(f i)^2)*(∑ i ∈ s,(g i)^2) := by
    rw [mul_pow,sq_sqrt hF,sq_sqrt hG]
  rw [← he] at h
  have hpos : 0 ≤ sqrt (∑ i ∈ s,(f i)^2)*sqrt (∑ i ∈ s,(g i)^2) := by positivity
  nlinarith only [h,hpos]

/-- S5.P04 finite inequality. The fixed-order subpower growth of the
prefactor is separately certified, not inferred from Cauchy alone. -/
theorem long_quotient_le_prefix_quad (j : ℕ) (α X : ℝ)
    (hj : 1≤j) (hα0 : 0<α) (hα1 : α<1) (hX : admissibleX X) :
    longQuotient j α X≤(log X-log (firstScale X))*green j (log X-log (firstScale X))*
      sqrt (∑ k ∈ Finset.Icc 2 (cofactorCutoff α X),(log (k:ℝ))^2/k)*sqrt (prefixQuad α X) := by
  let w := log X-log (firstScale X)
  let S := Finset.Icc 2 (cofactorCutoff α X)
  let f (k : ℕ) := log k/sqrt k
  let g := normalizedPrefix α X
  have hsum : (∑ k ∈ S,(f k)^2)=∑ k ∈ S,(log (k:ℝ))^2/k := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [f]
    rw [div_pow,sq_sqrt (Nat.cast_nonneg k)]
  have hCS := finite_real_cauchy S f g
  rw [hsum] at hCS
  have hG : 0≤green j w := (causal_green_nonneg_monotone j hj).2.2.1 _
  have hw : 0≤w := sub_nonneg.mpr (log_first_scale_le X hX)
  have hD := long_quotient_of_uniform_bound j α X
    (green j w*∑ k ∈ S,f k*g k) hj hX
    (fun t ht=>actual_long_mobius_prefix_bound j α X t hj hα0 hα1 hX ht)
  calc
    _ ≤ w*(green j w*∑ k ∈ S,f k*g k) := hD
    _ ≤ w*(green j w*(sqrt (∑ k ∈ S,(log (k:ℝ))^2/k)*sqrt (prefixQuad α X))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCS hG) hw
    _ = _ := by ring

theorem prefix_max_all_bdd (α X : ℝ) :
    BddAbove (insert 0 {a : ℝ | ∃ k : ℕ, 2≤k ∧ k≤cofactorCutoff α X ∧
      a=normalizedPrefix α X k}) := by
  classical
  let S := Finset.Icc 2 (cofactorCutoff α X)
  refine ⟨∑ k ∈ S,normalizedPrefix α X k,?_⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl|ha
  · exact Finset.sum_nonneg (fun k _=>normalized_prefix_nonneg α X k)
  · obtain ⟨k,hk,hK,rfl⟩ := ha
    exact Finset.single_le_sum (fun i _=>normalized_prefix_nonneg α X i)
      (Finset.mem_Icc.mpr ⟨hk,hK⟩)

theorem prefix_max_all_nonneg (α X : ℝ) : 0≤prefixMaxAll α X :=
  le_csSup (prefix_max_all_bdd α X) (Set.mem_insert _ _)

theorem normalized_prefix_le_all (α X : ℝ) (k : ℕ)
    (hk : k∈Finset.Icc 2 (cofactorCutoff α X)) :
    normalizedPrefix α X k≤prefixMaxAll α X := by
  apply le_csSup (prefix_max_all_bdd α X)
  exact Set.mem_insert_of_mem _ ⟨k,(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2,rfl⟩

/-- The factor 2 sqrt K is paid even when no cancellation is available. -/
theorem sum_inv_sqrt_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, (1:ℝ)/sqrt k≤2*sqrt K := by
  induction K with
  | zero => simp
  | succ n ih =>
    by_cases hn : 1≤n
    · have hset : Finset.Icc 2 (n+1)=insert (n+1) (Finset.Icc 2 n) := by
        ext k
        simp only [Finset.mem_Icc,Finset.mem_insert]
        omega
      have hnot : n+1∉Finset.Icc 2 n := by simp
      rw [hset,Finset.sum_insert hnot]
      have hpos : 0<sqrt ((n+1:ℕ):ℝ) := by positivity
      have hs : sqrt (n:ℝ) ≤ sqrt ((n+1:ℕ):ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (show n≤n+1 by omega))
      have he : sqrt ((n+1:ℕ):ℝ)^2-sqrt (n:ℝ)^2=1 := by
        rw [sq_sqrt (by positivity),sq_sqrt (Nat.cast_nonneg n),Nat.cast_succ]
        ring
      have hstep : 1/sqrt ((n+1:ℕ):ℝ)≤
          2*(sqrt ((n+1:ℕ):ℝ)-sqrt n) := by
        apply (div_le_iff₀ hpos).mpr
        have hprod := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs)
        nlinarith only [he,hprod]
      linarith only [ih,hstep]
    · have hz : n=0 := by omega
      subst n
      simp

theorem actual_cofactor_cutoff_le (α X : ℝ) (hX : admissibleX X) :
    (cofactorCutoff α X:ℝ)≤X^α*(log X)^(2*(1-α)) := by
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hT := Real.log_le_log (exp_pos (4:ℝ)) hX.1
  rw [Real.log_exp] at hT
  have hT0 : 0<log X := by linarith
  have hA : 0<firstScale X := by linarith [hX.2]
  have hpow : 0<(firstScale X)^(1-α) := Real.rpow_pos_of_pos hA _
  have hf : (firstScale X)^(1-α)<((cutoff α X+1:ℕ):ℝ) := by
    simpa only [cutoff, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((firstScale X)^(1-α))
  calc
    _ ≤ X/((cutoff α X+1:ℕ):ℝ) := Nat.floor_le (by positivity)
    _ ≤ X/(firstScale X)^(1-α) :=
      div_le_div_of_nonneg_left hX0.le hpow hf.le
    _ = _ := by
      unfold firstScale
      rw [Real.div_rpow hX0.le (sq_nonneg _),← Real.rpow_two (log X),
        ← Real.rpow_mul hT0.le]
      calc
        X/(X^(1-α)/(log X)^(2*(1-α))) =
            (X/X^(1-α))*(log X)^(2*(1-α)) := by
          rw [div_div_eq_mul_div]
          ring
        _ = _ := by
          congr 1
          calc
            X/X^(1-α)=X^(1:ℝ)/X^(1-α) := by rw [Real.rpow_one]
            _=X^α := by rw [← Real.rpow_sub hX0]; congr 1; ring

/-- S5.P05 max-prefix bound with the actual cofactor count, not a free
constant or an assumed subpower multiplicity. -/
theorem long_quotient_le_prefix_max (j : ℕ) (α X : ℝ)
    (hj : 1≤j) (hα0 : 0<α) (hα1 : α<1) (hX : admissibleX X) :
    longQuotient j α X≤2*(log X-log (firstScale X))*green j (log X-log (firstScale X))*
      log X*sqrt (cofactorCutoff α X)*prefixMaxAll α X ∧
    (cofactorCutoff α X:ℝ)≤X^α*(log X)^(2*(1-α)) := by
  let w := log X-log (firstScale X)
  let K := cofactorCutoff α X
  let S := Finset.Icc 2 K
  let B := prefixMaxAll α X
  have hX0 : 0<X := (Real.exp_pos _).trans_le hX.1
  have hT := Real.log_le_log (exp_pos (4:ℝ)) hX.1
  rw [Real.log_exp] at hT
  have hT0 : 0≤log X := by linarith
  have hB : 0≤B := prefix_max_all_nonneg α X
  have hK : (K:ℝ)≤X := calc
    _ ≤ X/((cutoff α X+1:ℕ):ℝ) := Nat.floor_le (by positivity)
    _ ≤ X := div_le_self hX0.le (by exact_mod_cast (show 1≤cutoff α X+1 by omega))
  have hs : ∑ k ∈ S,log k/sqrt k*normalizedPrefix α X k≤
      log X*B*(∑ k ∈ S,(1:ℝ)/sqrt k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk0 : 0<(k:ℝ) := by exact_mod_cast
      (show 0<k by have := (Finset.mem_Icc.mp hk).1; omega)
    have hk1 : 1≤(k:ℝ) := by exact_mod_cast
      (show 1≤k by have := (Finset.mem_Icc.mp hk).1; omega)
    have hkX : (k:ℝ)≤X := (by exact_mod_cast (Finset.mem_Icc.mp hk).2 :
      (k:ℝ)≤K).trans hK
    have hb := normalized_prefix_le_all α X k hk
    have hb0 := normalized_prefix_nonneg α X k
    have hlog := Real.log_le_log hk0 hkX
    have hlog0 := Real.log_nonneg hk1
    have hm := mul_le_mul hlog hb hb0 hT0
    have hh := div_le_div_of_nonneg_right hm (sqrt_nonneg (k:ℝ))
    convert hh using 1 <;> ring
  have hs' := hs.trans (mul_le_mul_of_nonneg_left (sum_inv_sqrt_le K)
    (mul_nonneg hT0 hB))
  have hG : 0≤green j w := (causal_green_nonneg_monotone j hj).2.2.1 _
  have hw : 0≤w := sub_nonneg.mpr (log_first_scale_le X hX)
  have hD := long_quotient_of_uniform_bound j α X
    (green j w*∑ k ∈ S,log k/sqrt k*normalizedPrefix α X k) hj hX
    (fun t ht=>actual_long_mobius_prefix_bound j α X t hj hα0 hα1 hX ht)
  refine ⟨?_,actual_cofactor_cutoff_le α X hX⟩
  calc
    _ ≤ w*(green j w*∑ k ∈ S,log k/sqrt k*normalizedPrefix α X k) := hD
    _ ≤ w*(green j w*(log X*B*(2*sqrt K))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' hG) hw
    _ = _ := by ring

end Zeta23.Step4Compression.Native.S5Prefix
