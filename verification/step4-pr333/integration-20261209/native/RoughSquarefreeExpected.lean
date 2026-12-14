import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree

/- Literal targets reconstructed from the archived finite identities.
   The definitions below are independent of the candidate modules. -/
noncomputable section
open scoped BigOperators Classical
namespace RoughSquarefreeExpected

def Rough (D n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → D < p

def short (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with d ≤ D,
    (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)

def long (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with D < d,
    (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)

def short_add_long : Prop :=
  ∀ D n : ℕ,
    short D n + long D n = ArithmeticFunction.vonMangoldt n

def short_eq_log_of_rough : Prop :=
  ∀ {D n : ℕ}, 1 ≤ D → n ≠ 0 → Rough D n →
    short D n = Real.log (n : ℝ)

def long_eq_neg_log_of_rough_squarefree_composite : Prop :=
  ∀ {D n : ℕ}, 1 ≤ D → Rough D n → Squarefree n → ¬ n.Prime →
    long D n = -Real.log (n : ℝ)

def long_eq_zero_of_rough_prime : Prop :=
  ∀ {D p : ℕ}, 1 ≤ D → Rough D p → p.Prime →
    long D p = 0

def weighted_long_decomposition : Prop :=
  ∀ (S : Finset ℕ) (w : ℕ → ℝ) {D : ℕ}, 1 ≤ D →
    (∑ n ∈ S, w n * long D n) =
      (∑ n ∈ S with ¬ Squarefree n, w n * long D n) +
      (∑ n ∈ S with Squarefree n ∧ ¬ Rough D n, w n * long D n) -
      (∑ n ∈ S with Squarefree n ∧ Rough D n ∧ ¬ n.Prime,
        w n * Real.log (n : ℝ))

def square_divisor_moebius_mask : Prop :=
  ∀ {n : ℕ}, n ≠ 0 →
    (∑ d ∈ n.divisors with d ^ 2 ∣ n, ArithmeticFunction.moebius d) =
      if Squarefree n then (1 : ℤ) else 0

def squarefree_product_moebius_mask : Prop :=
  ∀ {a m : ℕ}, Squarefree a → m ≠ 0 →
    (∑ d ∈ m.divisors with d ^ 2 ∣ m, ArithmeticFunction.moebius d) *
      (∑ c ∈ (a.gcd m).divisors, ArithmeticFunction.moebius c) =
      if Squarefree (a * m) then (1 : ℤ) else 0

def weighted_vonMangoldt_prime_and_proper_powers : Prop :=
  ∀ (S : Finset ℕ) (w : ℕ → ℝ),
    (∑ n ∈ S, w n * ArithmeticFunction.vonMangoldt n) =
      (∑ n ∈ S with n.Prime, w n * Real.log (n : ℝ)) +
      (∑ n ∈ S with IsPrimePow n ∧ ¬ n.Prime, w n * ArithmeticFunction.vonMangoldt n)

def weighted_prime_rough_balance : Prop :=
  ∀ (S : Finset ℕ) (w : ℕ → ℝ) {D : ℕ}, 1 ≤ D →
    (∑ n ∈ S with n.Prime, w n * Real.log (n : ℝ)) +
      (∑ n ∈ S with IsPrimePow n ∧ ¬ n.Prime, w n * ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ S with Squarefree n ∧ Rough D n ∧ ¬ n.Prime, w n * Real.log (n : ℝ)) =
    (∑ n ∈ S, w n * short D n) +
      (∑ n ∈ S with ¬ Squarefree n, w n * long D n) +
      (∑ n ∈ S with Squarefree n ∧ ¬ Rough D n, w n * long D n)

end RoughSquarefreeExpected
