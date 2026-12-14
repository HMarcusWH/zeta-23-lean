import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Literal comparisons for oriented ratios and finite ordered interactions. -/

open Finset
namespace SeparationExpected

def prime_pair_unique : Prop :=
  ∀ {p q r s : ℕ}, p.Prime → q.Prime → r.Prime → p ≠ q → q * r = s * p → p = r ∧ q = s

def fraction_gap : Prop :=
  ∀ {a c : ℤ} {b d : ℕ}, 0 < b → 0 < d → (a : ℝ) / b ≠ (c : ℝ) / d →
    1 / ((b : ℝ) * d) ≤ |(a : ℝ) / b - (c : ℝ) / d|

def fraction_gap_of_denominators_le : Prop :=
  ∀ {a c : ℤ} {b d : ℕ} {X : ℝ}, 0 < b → 0 < d → (b : ℝ) ≤ X → (d : ℝ) ≤ X →
    (a : ℝ) / b ≠ (c : ℝ) / d → 1 / X ^ 2 ≤ |(a : ℝ) / b - (c : ℝ) / d|

def distinct_prime_pairs_gap : Prop :=
  ∀ {p q r s : ℕ} {X : ℝ}, p.Prime → q.Prime → r.Prime → p < q →
    (p : ℝ) ≤ X → (r : ℝ) ≤ X → ¬(p = r ∧ q = s) →
      1 / X ^ 2 ≤ |(q : ℝ) / p - (s : ℝ) / r|

def degree {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R] (a : V) : ℕ :=
  (univ.filter (R a)).card

def edgeSum {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R] (f : V → V → ℝ) : ℝ :=
  ∑ a, ∑ b ∈ univ.filter (R a), f a b

def sum_abs_products_le_degree_energy : Prop :=
  ∀ {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R],
    (∀ a b, R a b → R b a) → ∀ {D : ℕ}, (∀ a, degree R a ≤ D) → ∀ v : V → ℝ,
      edgeSum R (fun a b => |v a * v b|) ≤ (D : ℝ) * ∑ a, v a ^ 2

def abs_masked_sum_le_degree_energy : Prop :=
  ∀ {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R],
    (∀ a b, R a b → R b a) → ∀ {D : ℕ}, (∀ a, degree R a ≤ D) →
    ∀ (v : V → ℝ) (m : V → V → ℝ), (∀ a b, R a b → |m a b| ≤ 1) →
      |edgeSum R (fun a b => m a b * (v a * v b))| ≤ (D : ℝ) * ∑ a, v a ^ 2

def abs_weighted_masks_le_degree_energy : Prop :=
  ∀ {V : Type*} [Fintype V] {J : Type*} [Fintype J]
    (graph : J → V → V → Prop) [∀ j, DecidableRel (graph j)] {D : ℕ},
    (∀ j a b, graph j a b → graph j b a) → (∀ j a, degree (graph j) a ≤ D) →
    ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → ∀ (v : J → V → ℝ) (m : J → V → V → ℝ),
    (∀ j a b, graph j a b → |m j a b| ≤ 1) →
    |∑ j, w j * edgeSum (graph j) (fun a b => m j a b * (v j a * v j b))| ≤
      (D : ℝ) * ∑ j, w j * ∑ a, v j a ^ 2

end SeparationExpected
