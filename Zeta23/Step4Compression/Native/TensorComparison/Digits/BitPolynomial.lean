import Zeta23.Step4Compression.Native.TensorComparison.Digits.FiniteIdentities
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The bit polynomial at every positive order

This proves the literal polynomial congruences used in ERH Lemma 19.3,
for every order and over every commutative coefficient ring. The finite
factor below is an explicit expression, with no division by factorials.
The ordered endomorphism windows and their slot cancellation are separate
constructions and are not asserted by this module.
-/

open scoped BigOperators

namespace Zeta23.Step4Compression.Native.TensorComparison.Digits

variable {R : Type*} [CommRing R]

/-- The explicit quotient of the upper binomial half by `x^k`. -/
def bitFactor (k : ℕ) (x : R) : R :=
  ∑ u ∈ Finset.range (2 * k),
    if k ≤ u then
      (Nat.choose (2 * k - 1) u : R) *
        x ^ (u - k) * (1 - x) ^ (2 * k - 1 - u)
    else 0

theorem bitPolynomial_zero_factor (k : ℕ) (x : R) :
    bitPolynomial k x = x ^ k * bitFactor k x := by
  rw [bitPolynomial, bitFactor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hku : k ≤ u
  · simp only [if_pos hku]
    have hp : x ^ u = x ^ k * x ^ (u - k) := by
      rw [← pow_add, Nat.add_sub_of_le hku]
    rw [hp]
    ring
  · simp [hku]

theorem bitPolynomial_complement (k : ℕ) (hk : 0 < k) (x : R) :
    bitPolynomial k x + bitPolynomial k (1 - x) = 1 := by
  let t (u : ℕ) : R :=
    (Nat.choose (2 * k - 1) u : R) * x ^ u * (1 - x) ^ (2 * k - 1 - u)
  have hfull : ∑ u ∈ Finset.range (2 * k), t u = 1 := by
    have hn : 2 * k - 1 + 1 = 2 * k := by omega
    have hbin := add_pow x (1 - x) (2 * k - 1)
    rw [show x + (1 - x) = 1 by ring, one_pow, hn] at hbin
    calc
      ∑ u ∈ Finset.range (2 * k), t u =
          ∑ u ∈ Finset.range (2 * k),
            x ^ u * (1 - x) ^ (2 * k - 1 - u) *
              (Nat.choose (2 * k - 1) u : R) := by
        apply Finset.sum_congr rfl
        intro u hu
        dsimp [t]
        ring
      _ = 1 := hbin.symm
  have hreflect : bitPolynomial k (1 - x) =
      ∑ u ∈ Finset.range (2 * k), if k ≤ u then 0 else t u := by
    unfold bitPolynomial
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro u hu
    have hu' : u < 2 * k := Finset.mem_range.mp hu
    have hle : u ≤ 2 * k - 1 := by omega
    have hsub : 2 * k - 1 - (2 * k - 1 - u) = u := by omega
    have hx : 1 - (1 - x) = x := by ring
    rw [Nat.choose_symm hle, hsub, hx]
    by_cases hku : k ≤ u
    · have hnot : ¬ k ≤ 2 * k - 1 - u := by omega
      simp [hku, hnot]
    · have hyes : k ≤ 2 * k - 1 - u := by omega
      simp only [if_pos hyes, if_neg hku]
      dsimp [t]
      ring
  rw [hreflect, bitPolynomial, ← Finset.sum_add_distrib]
  calc
    (∑ u ∈ Finset.range (2 * k),
      ((if k ≤ u then t u else 0) + (if k ≤ u then 0 else t u))) =
        ∑ u ∈ Finset.range (2 * k), t u := by
      apply Finset.sum_congr rfl
      intro u hu
      split_ifs <;> simp
    _ = 1 := hfull

theorem bitPolynomial_one_factor (k : ℕ) (hk : 0 < k) (x : R) :
    bitPolynomial k x - 1 = -(1 - x) ^ k * bitFactor k (1 - x) := by
  have hc := bitPolynomial_complement k hk x
  calc
    bitPolynomial k x - 1 = -bitPolynomial k (1 - x) := by
      calc
        bitPolynomial k x - 1 =
            bitPolynomial k x - (bitPolynomial k x + bitPolynomial k (1 - x)) := by
          rw [hc]
        _ = -bitPolynomial k (1 - x) := by ring
    _ = -(1 - x) ^ k * bitFactor k (1 - x) := by
      rw [bitPolynomial_zero_factor]
      ring

private theorem idempotent_mul_product (e a b : R) (he : e ^ 2 = e) :
    e * (a * b) = (e * a) * (e * b) := by
  calc
    e * (a * b) = e ^ 2 * (a * b) := by rw [he]
    _ = (e * a) * (e * b) := by ring

private theorem idempotent_mul_pow (e x y : R) (he : e ^ 2 = e)
    (hxy : e * x = e * y) (n : ℕ) : e * x ^ n = e * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ,
      idempotent_mul_product e (x ^ n) x he,
      idempotent_mul_product e (y ^ n) y he, ih, hxy]

private theorem bitPolynomial_projection (k : ℕ) (e x y : R)
    (he : e ^ 2 = e) (hxy : e * x = e * y) :
    e * bitPolynomial k x = e * bitPolynomial k y := by
  have hsub : e * (1 - x) = e * (1 - y) := by
    simp only [mul_sub, mul_one, hxy]
  rw [bitPolynomial, bitPolynomial, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hku : k ≤ u
  · simp only [if_pos hku]
    rw [idempotent_mul_product e _ _ he,
      idempotent_mul_product e _ _ he,
      idempotent_mul_product e _ _ he,
      idempotent_mul_product e _ _ he,
      idempotent_mul_pow e x y he hxy,
      idempotent_mul_pow e (1 - x) (1 - y) he hsub]
  · simp [hku]

/-- The complete idempotent expansion, before choosing a Taylor degree. -/
theorem bitPolynomial_idempotent_expansion (k : ℕ) (hk : 0 < k)
    (M Y : R) (hM : M ^ 2 = M) :
    bitPolynomial k (M + Y) =
      M + (1 - M) * bitPolynomial k Y - M * bitPolynomial k (-Y) := by
  have hE : (1 - M) ^ 2 = 1 - M := by
    calc
      (1 - M) ^ 2 = 1 - 2 * M + M ^ 2 := by ring
      _ = 1 - M := by rw [hM]; ring
  have h0 : (1 - M) * (M + Y) = (1 - M) * Y := by
    calc
      (1 - M) * (M + Y) = M - M ^ 2 + (1 - M) * Y := by ring
      _ = (1 - M) * Y := by rw [hM]; ring
  have h1 : M * (M + Y) = M * (1 + Y) := by
    calc
      M * (M + Y) = M ^ 2 + M * Y := by ring
      _ = M * (1 + Y) := by rw [hM]; ring
  have hc := bitPolynomial_complement k hk (-Y)
  rw [show 1 - (-Y) = 1 + Y by ring] at hc
  have hcomp : bitPolynomial k (1 + Y) = 1 - bitPolynomial k (-Y) := by
    calc
      bitPolynomial k (1 + Y) =
          bitPolynomial k (-Y) + bitPolynomial k (1 + Y) -
            bitPolynomial k (-Y) := by ring
      _ = 1 - bitPolynomial k (-Y) := by rw [hc]
  calc
    bitPolynomial k (M + Y) =
        (1 - M) * bitPolynomial k (M + Y) + M * bitPolynomial k (M + Y) := by ring
    _ = (1 - M) * bitPolynomial k Y + M * bitPolynomial k (1 + Y) := by
      rw [bitPolynomial_projection k (1 - M) (M + Y) Y hE h0,
        bitPolynomial_projection k M (M + Y) (1 + Y) hM h1]
    _ = M + (1 - M) * bitPolynomial k Y - M * bitPolynomial k (-Y) := by
      rw [hcomp]
      ring

/-- Every positive Taylor order below k vanishes at every idempotent. -/
theorem bitPolynomial_idempotent_flatness (k : ℕ) (hk : 0 < k)
    (M Y : R) (hM : M ^ 2 = M) :
    bitPolynomial k (M + Y) - M =
      Y ^ k * ((1 - M) * bitFactor k Y - (-1) ^ k * M * bitFactor k (-Y)) := by
  rw [bitPolynomial_idempotent_expansion k hk M Y hM,
    bitPolynomial_zero_factor k Y, bitPolynomial_zero_factor k (-Y)]
  have hp : (-Y) ^ k = (-1 : R) ^ k * Y ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hp]
  ring

theorem bitPolynomial_at_idempotent (k : ℕ) (hk : 0 < k)
    (M : R) (hM : M ^ 2 = M) : bitPolynomial k M = M := by
  have h := bitPolynomial_idempotent_flatness k hk M 0 hM
  apply sub_eq_zero.mp
  simpa [zero_pow (Nat.ne_of_gt hk)] using h

end Zeta23.Step4Compression.Native.TensorComparison.Digits
