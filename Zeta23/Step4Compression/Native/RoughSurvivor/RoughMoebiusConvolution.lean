import Zeta23.Step4Compression.Native.RoughSurvivor.MaskDefinitions
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Step4.RoughMoebius

open ArithmeticFunction Finset
open scoped Classical
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Every prime divisor of `n` belongs to the permitted class. -/
def Allowed (P : ℕ → Prop) (n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → P p

private theorem allowed_one (P : ℕ → Prop) : Allowed P 1 := by
  intro p hp h
  exact (hp.ne_one (Nat.eq_one_of_dvd_one h)).elim

private theorem allowed_mul (P : ℕ → Prop) (a b : ℕ) :
    Allowed P (a*b) ↔ Allowed P a ∧ Allowed P b := by
  constructor
  · exact fun h ↦ ⟨fun p hp hd ↦ h p hp (dvd_mul_of_dvd_left hd b),
      fun p hp hd ↦ h p hp (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨ha,hb⟩ p hp hd
    exact (hp.dvd_mul.mp hd).elim (ha p hp) (hb p hp)

private theorem allowed_prime_pow_succ (P : ℕ → Prop) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Allowed P (p^(k+1)) ↔ P p := by
  constructor
  · intro h
    exact h p hp (dvd_pow_self p (by omega))
  · intro h q hq hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
    exact heq.symm ▸ h

/-- Keep an arithmetic function on integer arguments whose prime divisors are permitted. -/
noncomputable def mask (P : ℕ → Prop) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ := by
  classical
  exact ⟨fun n ↦ if Allowed P n then f n else 0, by simp⟩

private theorem mask_apply (P : ℕ → Prop) (f : ArithmeticFunction ℤ) (n : ℕ) :
    mask P f n = if Allowed P n then f n else 0 := by classical rfl

private theorem mask_mult (P : ℕ → Prop) {f : ArithmeticFunction ℤ} (hf : f.IsMultiplicative) :
    (mask P f).IsMultiplicative := by
  classical
  refine ⟨by simp [mask_apply, allowed_one, hf.1], fun {a b} hab ↦ ?_⟩
  simp only [mask_apply, allowed_mul, hf.map_mul_of_coprime hab]
  by_cases ha : Allowed P a <;> by_cases hb : Allowed P b <;> simp [ha,hb]

private theorem zeta_mul_rough (P : ℕ → Prop) :
    (ζ : ArithmeticFunction ℤ) * mask (fun p ↦ ¬P p) μ = mask P ζ := by
  classical
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_zeta.natCast.mul (mask_mult _ isMultiplicative_moebius)) _
    (mask_mult _ isMultiplicative_zeta.natCast)).mpr
  intro p k hp
  cases k with
  | zero => simp [mask_apply, allowed_one]
  | succ k =>
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
    by_cases h : P p
    · simp [mask_apply, allowed_one, allowed_prime_pow_succ, hp, h, hp.ne_zero]
    · have hsum := DFunLike.congr_fun (coe_zeta_mul_moebius) (p^(k+1))
      rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ'] at hsum
      simpa [mask_apply, allowed_one, allowed_prime_pow_succ, hp, h,
        ArithmeticFunction.one_apply, hp.ne_one] using hsum

/-- The smooth indicator includes all powers of all permitted primes. Convolution removes
    precisely those primes from the support of the genuine Möbius function. -/
theorem smooth_mul_moebius (P : ℕ → Prop) :
    mask P (ζ : ArithmeticFunction ℤ) * μ = mask (fun p ↦ ¬P p) μ := by
  rw [← zeta_mul_rough, mul_comm (ζ : ArithmeticFunction ℤ), mul_assoc, coe_zeta_mul_moebius,
    mul_one]

/-- For every cutoff and every integer, sum over actual smooth divisors (with multiplicities
    in their prime factorizations permitted) to recover the strictly rough Möbius value. -/
theorem cutoff_divisor_identity (Q n : ℕ) :
    (∑ d ∈ n.divisors.filter (Allowed (fun p ↦ p ≤ Q)), μ (n/d)) =
      if (∀ p, p.Prime → p ∣ n → Q < p) then μ n else 0 := by
  classical
  have h := DFunLike.congr_fun (smooth_mul_moebius (fun p ↦ p ≤ Q)) n
  rw [mul_apply, Nat.sum_divisorsAntidiagonal
    (fun d k ↦ mask (fun p ↦ p ≤ Q) (ζ : ArithmeticFunction ℤ) d * μ k)] at h
  rw [Finset.sum_filter]
  convert h using 1
  · apply Finset.sum_congr rfl
    intro d hd
    have hpos := Nat.pos_of_mem_divisors hd
    by_cases hp : Allowed (fun p ↦ p ≤ Q) d <;>
      simp [mask_apply, hp, ArithmeticFunction.natCoe_apply, hpos.ne']
  · by_cases hrough : ∀ p, p.Prime → p ∣ n → Q < p
    · have hallowed : Allowed (fun p ↦ ¬p ≤ Q) n := fun p hp hd ↦ not_le.mpr (hrough p hp hd)
      rw [if_pos hrough, mask_apply, if_pos hallowed]
    · have hallowed : ¬Allowed (fun p ↦ ¬p ≤ Q) n :=
        fun h ↦ hrough fun p hp hd ↦ lt_of_not_ge (h p hp hd)
      rw [if_neg hrough, mask_apply, if_neg hallowed]

#print axioms smooth_mul_moebius
#print axioms cutoff_divisor_identity

end Step4.RoughMoebius

namespace Zeta23.Step4Compression.Native.RoughSurvivor

open scoped Classical

/-- The native real rough mask is the cast of the exact smooth-divisor sum.
This also holds at zero, where the set of divisors is empty. -/
theorem roughMobius_eq_smooth_divisor_sum (y n : ℕ) :
    roughMobius y n =
      ((∑ d ∈ n.divisors.filter (smoothLabel y), ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) := by
  have h : (∑ d ∈ n.divisors.filter (smoothLabel y), ArithmeticFunction.moebius (n / d)) =
      if roughLabel y n then ArithmeticFunction.moebius n else 0 :=
    _root_.Step4.RoughMoebius.cutoff_divisor_identity y n
  rw [h]
  by_cases hn : roughLabel y n <;> simp [roughMobius, hn]

end Zeta23.Step4Compression.Native.RoughSurvivor
