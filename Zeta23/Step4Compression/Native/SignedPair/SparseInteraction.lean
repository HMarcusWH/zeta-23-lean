import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Ordered interactions on a finite symmetric support. Loops are allowed. -/

open Finset

namespace Step4.SparseInteraction

variable {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]

def degree (a : V) : ℕ := (univ.filter (R a)).card

def edgeSum (f : V → V → ℝ) : ℝ := ∑ a, ∑ b ∈ univ.filter (R a), f a b

private theorem transpose (hR : ∀ a b, R a b → R b a) (f : V → V → ℝ) :
    edgeSum R f = edgeSum R (fun a b => f b a) := by
  unfold edgeSum
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : R a b
  · simp [h, hR a b h]
  · have h' : ¬ R b a := fun hab => h (hR b a hab)
    simp [h, h']

private theorem vertex_square_sum_le {D : ℕ} (hd : ∀ a, degree R a ≤ D) (v : V → ℝ) :
    edgeSum R (fun a _ => v a ^ 2) ≤ (D : ℝ) * ∑ a, v a ^ 2 := by
  unfold edgeSum
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  simp only [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd a) (sq_nonneg _)

/-- Bound the absolute mass of every ordered pair in the symmetric relation. -/
theorem sum_abs_products_le_degree_energy (hR : ∀ a b, R a b → R b a)
    {D : ℕ} (hd : ∀ a, degree R a ≤ D) (v : V → ℝ) :
    edgeSum R (fun a b => |v a * v b|) ≤ (D : ℝ) * ∑ a, v a ^ 2 := by
  have twice : 2 * edgeSum R (fun a b => |v a * v b|) ≤
      edgeSum R (fun a b => v a ^ 2 + v b ^ 2) := by
    unfold edgeSum
    simp only [mul_sum]
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro b _
    rw [abs_mul]
    nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
  have splitSum : edgeSum R (fun a b => v a ^ 2 + v b ^ 2) =
      edgeSum R (fun a _ => v a ^ 2) + edgeSum R (fun _ b => v b ^ 2) := by
    simp only [edgeSum, sum_add_distrib]
  have flip := transpose R hR (fun a _ => v a ^ 2)
  rw [splitSum, ← flip] at twice
  linarith [vertex_square_sum_le R hd v]

private theorem abs_edgeSum_le (f : V → V → ℝ) :
    |edgeSum R f| ≤ edgeSum R (fun a b => |f a b|) := by
  unfold edgeSum
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun a _ => abs_sum_le_sum_abs _ _

/-- Edge coefficients may have arbitrary signs and need not be symmetric. -/
theorem abs_masked_sum_le_degree_energy (hR : ∀ a b, R a b → R b a)
    {D : ℕ} (hd : ∀ a, degree R a ≤ D) (v : V → ℝ) (m : V → V → ℝ)
    (hm : ∀ a b, R a b → |m a b| ≤ 1) :
    |edgeSum R (fun a b => m a b * (v a * v b))| ≤ (D : ℝ) * ∑ a, v a ^ 2 := by
  apply (abs_edgeSum_le R _).trans
  apply le_trans _ (sum_abs_products_le_degree_energy R hR hd v)
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b hb
  change |m a b * (v a * v b)| ≤ |v a * v b|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hm a b (mem_filter.mp hb).2)

omit R [DecidableRel R] in
/-- Observation-dependent graphs, with nonnegative quadrature weights. -/
theorem abs_weighted_masks_le_degree_energy {J : Type*} [Fintype J]
    (graph : J → V → V → Prop) [∀ j, DecidableRel (graph j)] {D : ℕ}
    (hsym : ∀ j a b, graph j a b → graph j b a)
    (hdeg : ∀ j a, degree (graph j) a ≤ D)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (v : J → V → ℝ) (m : J → V → V → ℝ)
    (hm : ∀ j a b, graph j a b → |m j a b| ≤ 1) :
    |∑ j, w j * edgeSum (graph j) (fun a b => m j a b * (v j a * v j b))| ≤
      (D : ℝ) * ∑ j, w j * ∑ a, v j a ^ 2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (hw j), mul_left_comm (D : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (abs_masked_sum_le_degree_energy (graph j) (hsym j) (hdeg j) (v j) (m j) (hm j))
    (hw j)

#print axioms sum_abs_products_le_degree_energy
#print axioms abs_masked_sum_le_degree_energy
#print axioms abs_weighted_masks_le_degree_energy

end Step4.SparseInteraction
