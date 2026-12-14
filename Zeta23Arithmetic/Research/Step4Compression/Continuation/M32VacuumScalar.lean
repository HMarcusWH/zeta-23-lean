import Lean.Elab.Tactic.NormCast
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M32OrderedProduct

/-! M32 candidate scalar and norm receivers for the actual Rallis vacuum-tail
argument. The adelic lattice-count theorem, infinite sum, source transports,
and triangle instantiation are separate paper-level obligations.
No compiler qualification is claimed. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped BigOperators

/-- Finite product majorant, including empty support. -/
theorem m32_complement_product {I : Type*} (s : Finset I) (a : I → ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hai := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    have htail := ih hs
    have hsum : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j hj => (hs j hj).1
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc
      _ ≤ (1-a i)*(1-∑ j ∈ s, a j) := by
        nlinarith only [mul_nonneg hai.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr hai.2)

/-- Price of a finite Euler-product majorant after removing the unit term. -/
theorem m32_inverse_product_tail (s p : ℝ) (hs : 0 ≤ s) (hhalf : s ≤ 1/2)
    (hp : 1-s ≤ p) : p⁻¹-1 ≤ 2*s := by
  have hpos : 0 < p := by linarith only [hhalf,hp]
  have hn : 0 ≤ 1+2*s := by linarith
  have hmul : 1 ≤ (1+2*s)*p := calc
    _ ≤ (1+2*s)*(1-s) := by
      nlinarith only [mul_nonneg hs (show 0 ≤ 1-2*s by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hn
  have hdiv : 1/p ≤ 1+2*s := (div_le_iff₀ hpos).mpr hmul
  rw [← one_div]
  linarith only [hdiv]

/-- Exact scalar summability budget. The paper-level lattice count supplies
s <= 2*n/q and the large rank supplies 800*r^4 <= q, with q = 2^k. -/
theorem m32_global_vacuum_price (r m n q s p : ℝ)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hmr : m ≤ r) (hn : 0 ≤ n)
    (hnr : n ≤ r^3) (hq : 800*r^4 ≤ q) (hs : 0 ≤ s)
    (hsum : s ≤ 2*n/q) (hp : 1-s ≤ p) :
    p⁻¹-1 ≤ 1/(200*m) := by
  have hr0 : 0 < r := by linarith
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := (by positivity : 0 < 800*r^4).trans_le hq
  have hr3 : 0 ≤ r^3 := by positivity
  have hmul : (2*n)*(400*r) ≤ q := calc
    _ ≤ (2*r^3)*(400*r) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnr (by norm_num)) (by positivity)
    _ = 800*r^4 := by ring
    _ ≤ _ := hq
  have hs' : s ≤ 1/(400*r) := hsum.trans
    ((div_le_div_iff₀ hq0 (by positivity)).mpr (by simpa using hmul))
  have hhalf : s ≤ 1/2 := hs'.trans (by
    apply (div_le_iff₀ (by positivity : 0 < 400*r)).mpr
    linarith only [hr])
  have htail := m32_inverse_product_tail s p hs hhalf hp
  have hlast : 2*s ≤ 1/(200*r) := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0:ℝ) ≤ 2 by norm_num)
    calc
      _ ≤ 2*(1/(400*r)) := h
      _ = _ := by ring
  exact htail.trans (hlast.trans (div_le_div_of_nonneg_left (by norm_num)
    (by positivity : 0 < 200*m) (mul_le_mul_of_nonneg_left hmr (by norm_num))))

/-- Bernoulli lower bound used for the noncommuting product, proved here
without a theorem-name dependency on a particular Mathlib Bernoulli API. -/
theorem m32_one_sub_power (m : ℕ) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) :
    1-(m:ℝ)*e ≤ (1-e)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnon : 0 ≤ 1-e := sub_nonneg.mpr he1
    have hmn : 0 ≤ (m:ℝ)*e^2 := by positivity
    rw [pow_succ]
    push_cast
    calc
      _ ≤ (1-(m:ℝ)*e)*(1-e) := by nlinarith only [hmn]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hnon

/-- The conservative 1/200 total tail budget gives a condition ratio below 2. -/
theorem m32_chain_condition_ratio (m : ℕ) (e : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hbudget : (m:ℝ)*e ≤ 1/200) :
    (199/200:ℝ) ≤ (1-e)^m ∧ (1+e)^m ≤ (200/199:ℝ) ∧
    (1+e)^m/(1-e)^m ≤ (200/199:ℝ)^2 ∧ (200/199:ℝ)^2 < 2 := by
  have hmin : (199/200:ℝ) ≤ (1-e)^m := by
    linarith only [m32_one_sub_power m e he he1,hbudget]
  have hp : 0 < (1-e)^m := (by norm_num : (0:ℝ) < 199/200).trans_le hmin
  have hnon : 0 ≤ 1+e := by linarith
  have hprod0 : 0 ≤ (1+e)*(1-e) := mul_nonneg hnon (sub_nonneg.mpr he1)
  have hprod1 : (1+e)*(1-e) ≤ 1 := by nlinarith only [sq_nonneg e]
  have hpow := pow_le_pow_left₀ hprod0 hprod1 m
  rw [mul_pow,one_pow] at hpow
  have hmax : (1+e)^m ≤ (200/199:ℝ) := by
    have h := (mul_le_mul_of_nonneg_left hmin (pow_nonneg hnon m)).trans hpow
    linarith only [h]
  refine ⟨hmin,hmax,?_,by norm_num⟩
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ (200/199:ℝ) := hmax
    _ = (200/199:ℝ)^2*(199/200:ℝ) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)

section Norms
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- An identity plus an operator error bounded on every vector has a
multiplicative two-sided norm estimate. No self-adjointness is needed. -/
theorem m32_near_identity_norm (A : W →ₗ[ℂ] W) (e : ℝ)
    (h : ∀ x, ‖A x-x‖ ≤ e*‖x‖) :
    ∀ x, (1-e)*‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ (1+e)*‖x‖ := by
  intro x
  have hu : ‖A x‖ ≤ ‖A x-x‖+‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (A x-x) x
  have hl : ‖x‖ ≤ ‖A x-x‖+‖A x‖ := by
    simpa only [sub_add_cancel,norm_sub_rev x (A x)] using norm_add_le (x-A x) (A x)
  constructor <;> nlinarith only [hu,hl,h x]

/-- Norm control for every vector under an ordered product of operators.
The local estimates are a premise; no actual adelic theorem is claimed here. -/
theorem m32_ordered_product_norm (A : ℕ → W →ₗ[ℂ] W) (e : ℝ)
    (he : 0 ≤ e) (he1 : e ≤ 1)
    (h : ∀ i x, (1-e)*‖x‖ ≤ ‖A i x‖ ∧ ‖A i x‖ ≤ (1+e)*‖x‖)
    (m : ℕ) (x : W) :
    (1-e)^m*‖x‖ ≤ ‖m32OrderedProduct A m x‖ ∧
    ‖m32OrderedProduct A m x‖ ≤ (1+e)^m*‖x‖ := by
  induction m generalizing x with
  | zero => simp [m32OrderedProduct]
  | succ m ih =>
    obtain ⟨hl,hu⟩ := ih (A m x)
    obtain ⟨hsl,hsu⟩ := h m x
    change (1-e)^(m+1)*‖x‖ ≤ ‖m32OrderedProduct A m (A m x)‖ ∧
      ‖m32OrderedProduct A m (A m x)‖ ≤ (1+e)^(m+1)*‖x‖
    constructor
    · calc
        _ = (1-e)^m*((1-e)*‖x‖) := by rw [pow_succ,mul_assoc]
        _ ≤ (1-e)^m*‖A m x‖ := mul_le_mul_of_nonneg_left hsl (pow_nonneg (sub_nonneg.mpr he1) m)
        _ ≤ _ := hl
    · calc
        _ ≤ (1+e)^m*‖A m x‖ := hu
        _ ≤ (1+e)^m*((1+e)*‖x‖) := mul_le_mul_of_nonneg_left hsu (pow_nonneg (by linarith) m)
        _ = _ := by rw [pow_succ,mul_assoc]
end Norms

end Zeta23Arithmetic.Research.Step4Compression.Continuation
