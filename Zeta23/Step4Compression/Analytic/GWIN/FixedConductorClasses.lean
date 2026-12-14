module

public import Zeta23.Step4Compression.Analytic.GWIN.FixedConductorTransfer
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Data.Nat.Totient

/-! CRT class summation for the fixed-conductor selector. -/
public section
noncomputable section
open Real Set Filter Finset ArithmeticFunction
namespace Zeta23.Step4Compression.Analytic.GWIN

@[expose] def vkRate (c x : ℝ) : ℝ :=
  exp (-c*((log x)^(3/5:ℝ)/(log (log x))^(1/5:ℝ)))

/-- Finite linear combinations of class estimates at a common fixed modulus. -/
theorem finite_class_count_vk {ι : Type*} [Fintype ι]
    (weight density : ι → ℝ) (count : ι → ℝ → ℝ) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (bounds : ∀ i, ∀ᶠ x : ℝ in atTop, |count i x - density i*x| ≤ C*x*vkRate c x) :
    FixedConductorChebyshev (fun x => ∑ i, weight i * count i x) (∑ i, weight i * density i) := by
  let W := ∑ i, |weight i|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply fixed_conductor_chebyshev_of_vinogradov_korobov (C:= (W+1)*C)
    (c:=c) (mul_pos (by linarith) hC) hc
  filter_upwards [Filter.eventually_all.mpr bounds,eventually_ge_atTop (0:ℝ)] with x h hx
  calc
    _ = |∑ i, weight i*(count i x-density i*x)| := by
      congr 1; rw [Finset.sum_mul,← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl
      intro i _; ring
    _ ≤ ∑ i, |weight i| * |count i x-density i*x| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => weight i*(count i x-density i*x)) univ
    _ ≤ ∑ i, |weight i| * (C*x*vkRate c x) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = W*(C*x*vkRate c x) := (Finset.sum_mul ..).symm
    _ ≤ (W+1)*(C*x*vkRate c x) := by
      apply mul_le_mul_of_nonneg_right (by linarith)
      exact mul_nonneg (mul_nonneg hC.le hx) (exp_pos _).le
    _ = _ := by unfold vkRate; ring

/-- Finite disjoint residue fibers recover the original weighted sum exactly. -/
theorem sum_by_class {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ℕ)
    (key : ℕ → ι) (w : ι → ℝ) (a : ℕ → ℝ) :
    (∑ n ∈ S, a n*w (key n)) = ∑ r : ι, w r*(∑ n ∈ S, if key n=r then a n else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  simp [mul_ite,mul_comm]

/-- Every O(log x) contribution is dominated by the fixed-modulus VK error
in the unnormalized count. -/
theorem log_le_count_vk (c : ℝ) (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, log x ≤ x*vkRate c x := by
  have large : ∀ᶠ u : ℝ in atTop, u ≤ exp u * exp (-c*(u^(3/5:ℝ)/(log u)^(1/5:ℝ))) := by
    have little := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound (show (0:ℝ)<1/2 by norm_num)
    filter_upwards [little,tendsto_log_atTop.eventually_ge_atTop 1,
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_ge_atTop (2*c),
      eventually_gt_atTop (1:ℝ)] with u hlog h1 hpow hu
    have h0 := zero_lt_one.trans hu
    have hl := log_pos hu
    have denom : 1 ≤ (log u)^(1/5:ℝ) := one_le_rpow h1 (by norm_num)
    have hF := div_le_self (rpow_nonneg h0.le (3/5:ℝ)) denom
    have hlow : 2*c * u^(3/5:ℝ) ≤ u := by
      convert mul_le_mul_of_nonneg_right hpow (rpow_pos_of_pos h0 (3/5:ℝ)).le using 1
      rw [← Real.rpow_add h0]; norm_num
    have hlog' : log u ≤ (1/2:ℝ)*u := by
      simpa only [Real.norm_eq_abs,abs_of_pos hl,rpow_one,abs_of_pos h0] using hlog
    calc
      u = exp (log u) := (exp_log h0).symm
      _ ≤ exp (u + -c*(u^(3/5:ℝ)/(log u)^(1/5:ℝ))) :=
        exp_le_exp.mpr (by nlinarith only [hlog',hlow,mul_le_mul_of_nonneg_left hF hc.le])
      _ = _ := exp_add _ _
  filter_upwards [tendsto_log_atTop.eventually large,eventually_gt_atTop (0:ℝ)] with x hw hx
  simpa only [vkRate,exp_log hx] using hw

/-- A fixed prime's powers in any subset of the integers ≤ N contribute
at most log N. All contributing powers divide d^(log_d N). -/
theorem prime_divisor_class_le_log (d N : ℕ) (hd : d.Prime) (hN : 1 ≤ N)
    (a : ℕ → ℝ) (ha : ∀ n, a n ≤ vonMangoldt n) :
    (∑ n ∈ Icc 1 N, if d ∣ n then a n else 0) ≤ Real.log N := by
  classical
  let K := d ^ Nat.log d N
  have hK : K ≠ 0 := pow_ne_zero _ hd.ne_zero
  have hKN : K ≤ N := Nat.pow_log_le_self d (by omega)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, if n ∈ K.divisors then vonMangoldt n else 0 := by
      apply sum_le_sum; intro n hn
      split_ifs with hdn hmem hmem
      · exact ha n
      · apply (ha n).trans
        apply le_of_eq (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr ?_)
        intro hpower
        obtain ⟨p,k,pprime,_,rfl⟩ := (isPrimePow_nat_iff n).mp hpower
        have hdp : d = p := (Nat.prime_dvd_prime_iff_eq hd pprime).mp (hd.dvd_of_dvd_pow hdn)
        subst p
        apply hmem (Nat.mem_divisors.mpr ⟨pow_dvd_pow d (Nat.le_log_of_pow_le hd.one_lt (mem_Icc.mp hn).2), hK⟩)
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ K.divisors), vonMangoldt n := by rw [Finset.sum_filter]
    _ ≤ ∑ n ∈ K.divisors, vonMangoldt n := sum_le_sum_of_subset_of_nonneg
      (fun _ hn => (mem_filter.mp hn).2) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log K := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log N := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)) (by exact_mod_cast hKN)

/-- The quadratic weight has mass d−1 on the reduced fibers over 1 mod M. -/
theorem legendre_weight_density (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d ≠ 2) (hc : M.Coprime d) :
    (∑ r : ZMod d, (1 - (quadraticChar (ZMod d) r : ℝ)) *
      (if r=0 then 0 else 1/((M*d).totient:ℝ))) = 1/(M.totient:ℝ) := by
  classical
  have hp : d.Prime := Fact.out
  have hchar := quadraticChar_sum_zero (F:=ZMod d) (by simpa only [ZMod.ringChar_zmod_n] using hd)
  have hz : (∑ r : ZMod d, (quadraticChar (ZMod d) r : ℝ)) = 0 := by exact_mod_cast hchar
  have hweight : (∑ r : ZMod d, (1 - (quadraticChar (ZMod d) r : ℝ))) = d := by
    rw [Finset.sum_sub_distrib,hz,sub_zero]; simp
  have hrest := Finset.univ.sum_erase_add (fun r : ZMod d => 1-(quadraticChar (ZMod d) r : ℝ))
    (Finset.mem_univ (0 : ZMod d))
  rw [hweight] at hrest
  simp only [quadraticChar_zero, Int.cast_zero,sub_zero] at hrest
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod d))]
  simp only [ite_true, mul_zero, add_zero]
  have rewrite_weight (r : ZMod d) (hr : r ∈ univ.erase 0) :
      (if r=0 then (0:ℝ) else 1/((M*d).totient:ℝ)) = 1/((M*d).totient:ℝ) :=
    by simp [(mem_erase.mp hr).1]
  simp_rw [Finset.sum_congr rfl (fun r hr => congrArg (fun t => (1-(quadraticChar (ZMod d) r : ℝ))*t)
    (rewrite_weight r hr))]
  rw [← Finset.sum_mul, show (∑ r ∈ univ.erase 0, (1-(quadraticChar (ZMod d) r : ℝ))) = (d:ℝ)-1 by linarith,
      Nat.totient_mul hc,Nat.totient_prime hp]
  have hpos : (1:ℝ) < d := by exact_mod_cast hp.one_lt
  have hm : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  push_cast [Nat.one_le_iff_ne_zero.mpr hp.ne_zero]
  field_simp [ne_of_gt hm, ne_of_gt (sub_pos.mpr hpos)]

/-- The classical prime number theorem in arithmetic progressions, stated
for the von Mangoldt function at one fixed modulus. Koukoulopoulos,
*Compositio Math.* 149 (2013), Theorem 1.1, supplies this estimate. -/
@[expose] def FixedModulusAPVK (q : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ a : ZMod q, IsUnit a →
    ∀ᶠ x : ℝ in atTop,
      |(∑ k ∈ Finset.Icc 1 ⌊x⌋₊, if (k : ZMod q)=a then vonMangoldt k else 0)
        - (1/(q.totient:ℝ))*x| ≤ C*x*vkRate c x

/-- CRT reduction at the actual weighted count. The class over 0 mod d is
handled by the prime-power divisor bound. -/
theorem weighted_ap_count_of_vk (d M : ℕ) [Fact d.Prime] [NeZero M] (hd : d ≠ 2)
    (hc : M.Coprime d) (ap : FixedModulusAPVK (M*d)) :
    FixedConductorChebyshev
      (fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (if (n:ZMod M)=1 then vonMangoldt n else 0) *
          (1 - (quadraticChar (ZMod d) (n:ZMod d):ℝ))) (1/(M.totient:ℝ)) := by
  classical
  let a (n : ℕ) := if (n:ZMod M)=1 then vonMangoldt n else 0
  let count (r : ZMod d) (x : ℝ) :=
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, if (k:ZMod d)=r then a k else 0
  let density (r : ZMod d) : ℝ := if r=0 then 0 else 1/((M*d).totient:ℝ)
  let weight (r : ZMod d) : ℝ := 1 - (quadraticChar (ZMod d) r : ℝ)
  obtain ⟨C,hC,c,hc',hAP⟩ := ap
  have ha0 (n : ℕ) : 0 ≤ a n := by dsimp [a]; split <;> simp
  have ha (n : ℕ) : a n ≤ vonMangoldt n := by dsimp [a]; split <;> simp
  have allclasses (r : ZMod d) : ∀ᶠ x : ℝ in atTop,
      |count r x - density r*x| ≤ (C+1)*x*vkRate c x := by
    have grow (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x*vkRate c x := mul_nonneg hx (exp_pos _).le
    by_cases hr : r=0
    · subst r
      filter_upwards [log_le_count_vk c hc',eventually_ge_atTop (1:ℝ)] with x he hx
      have hn : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff _).mpr hx
      have h := prime_divisor_class_le_log d _ Fact.out hn a ha
      have hn0 : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (show 0<⌊x⌋₊ by omega)
      have h0 : 0 ≤ count 0 x := Finset.sum_nonneg fun k _ => by split <;> simp [ha0]
      simp only [density, ite_true,zero_mul,sub_zero,abs_of_nonneg h0]
      calc
        _ ≤ log (⌊x⌋₊:ℝ) := by simpa only [count,ZMod.natCast_eq_zero_iff] using h
        _ ≤ log x := Real.log_le_log hn0 (Nat.floor_le (zero_le_one.trans hx))
        _ ≤ x*vkRate c x := he
        _ ≤ _ := by nlinarith only [mul_nonneg hC.le (grow x (zero_le_one.trans hx))]
    · let e := ZMod.chineseRemainder hc
      let z := e.symm (1,r)
      have hunit : IsUnit z := (Prod.isUnit_iff.mpr ⟨isUnit_one,isUnit_iff_ne_zero.mpr hr⟩).map e.symm.toMonoidHom
      have eqclass (n : ℕ) : (n:ZMod (M*d))=z ↔ (n:ZMod M)=1 ∧ (n:ZMod d)=r := by
        rw [← e.injective.eq_iff]
        simp [z,Prod.ext_iff]
      have eqcount (x : ℝ) : count r x =
          ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, if (k:ZMod (M*d))=z then vonMangoldt k else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hm : (n:ZMod M)=1 <;> by_cases hd' : (n:ZMod d)=r <;> simp [a,eqclass,hm,hd']
      filter_upwards [hAP z hunit,eventually_ge_atTop (0:ℝ)] with x hh hx
      rw [eqcount,show density r=1/((M*d).totient:ℝ) from by simp [density,hr]]
      exact hh.trans (by nlinarith only [grow x hx])
  have combined := finite_class_count_vk weight density count (by linarith : 0 < C+1) hc' allclasses
  have hsum : (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n*weight (n:ZMod d)) =
      (fun x : ℝ => ∑ r : ZMod d, weight r * count r x) :=
    funext fun x => sum_by_class _ _ _ _
  rw [← hsum,show (∑ i, weight i * density i)=1/(M.totient:ℝ) from legendre_weight_density d M hd hc] at combined
  exact combined

end Zeta23.Step4Compression.Analytic.GWIN
