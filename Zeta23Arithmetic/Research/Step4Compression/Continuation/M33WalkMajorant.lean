import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33M34WalkWordsDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! M33: finite weighted lattice-walk majorant. A uniform outgoing weight
bound is charged once per step, and every finite chosen path family lives in
one finite vertex set. The actual DVR neighbor/adelic endpoint join is
separate. No proof qualification is claimed. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped BigOperators

/-- Sum over all length-n walks in one finite vertex set; no commutation or
local independence assumption, and the zero-length walk is retained. -/
theorem m33_walk_mass_bound {X : Type*} (vertices : Finset X)
    (edge : X → X → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hpos : ∀ x y, 0 ≤ edge x y)
    (hrow : ∀ x, (∑ y ∈ vertices, edge x y) ≤ s) :
    ∀ n x, 0 ≤ m33WalkMass vertices edge n x ∧
      m33WalkMass vertices edge n x ≤ s^n := by
  intro n
  induction n with
  | zero => intro x; simp [m33WalkMass]
  | succ n ih =>
    intro x
    rw [m33WalkMass]
    refine ⟨Finset.sum_nonneg (fun y _ => mul_nonneg (hpos x y) (ih y).1), ?_⟩
    calc
      _ ≤ ∑ y ∈ vertices, edge x y * s^n :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (ih y).2 (hpos x y))
      _ = (∑ y ∈ vertices, edge x y) * s^n := by rw [Finset.sum_mul]
      _ ≤ s * s^n := mul_le_mul_of_nonneg_right (hrow x) (pow_nonneg hs n)
      _ = s^(n+1) := by rw [pow_succ]; ring

/-- A finite nonempty-length walk mass is at most the geometric tail.
The proof keeps the final remainder rather than appealing to a formal
infinite-product interchange. -/
theorem m33_geometric_partial (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, s^(n+1)) ≤ s/(1-s) := by
  have htel : (1-s) * (∑ n ∈ Finset.range N, s^(n+1)) = s-s^(N+1) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  apply (le_div_iff₀ (sub_pos.mpr h1)).mpr
  have hp : 0 ≤ s^(N+1) := pow_nonneg hs _
  rw [mul_comm, htel]
  linarith

/-- Finite path majorant, uniform in the chosen vertex set and length cap. -/
theorem m33_walk_tail_bound {X : Type*} (vertices : Finset X)
    (edge : X → X → ℝ) (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1)
    (hpos : ∀ x y, 0 ≤ edge x y)
    (hrow : ∀ x, (∑ y ∈ vertices, edge x y) ≤ s) (N : ℕ) (x : X) :
    (∑ n ∈ Finset.range N, m33WalkMass vertices edge (n+1) x) ≤ s/(1-s) := by
  exact (Finset.sum_le_sum (fun n _ =>
    (m33_walk_mass_bound vertices edge s hs hpos hrow (n+1) x).2)).trans
      (m33_geometric_partial s hs h1 N)

/-- One-sided step bound for two directions. Replaces exact projective-line
cardinality with two injections into a space of cardinality q^r. -/
theorem m33_coarse_step_weight (q r : ℝ) (hq : 2 ≤ q) (_hr : 0 ≤ r) :
    (2*q^r) * q^(-(3*r/2)) ≤ q^(-(r/2-1)) := by
  have hq0 : 0 < q := by linarith
  calc
    _ = 2 * q^(-r/2) := by
      rw [mul_assoc, ← Real.rpow_add hq0]
      congr 2; ring
    _ ≤ q * q^(-r/2) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = q^(1:ℝ) * q^(-r/2) := by rw [Real.rpow_one]
    _ = q^(1+(-r/2)) := (Real.rpow_add hq0 _ _).symm
    _ = q^(-(r/2-1)) := by congr 1; ring

/-- Final geometric price. The majorant s <= 1/(400r) must be obtained
from the actual field-degree/rank and local-step count. -/
theorem m33_geometric_price (r m s : ℝ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hmr : m ≤ r) (hs : 0 ≤ s) (hsmall : s ≤ 1/(400*r)) :
    s < 1 ∧ s/(1-s) ≤ 1/(200*m) := by
  have hr0 : 0 < r := by linarith
  have hm0 : 0 < m := by linarith
  have hhalf : s ≤ 1/2 := hsmall.trans (by
    apply (div_le_iff₀ (show 0 < 400*r by positivity)).mpr
    linarith)
  have h1 : s < 1 := by linarith
  refine ⟨h1, ?_⟩
  have h2 : s/(1-s) ≤ 2*s := by
    apply (div_le_iff₀ (sub_pos.mpr h1)).mpr
    nlinarith only [mul_nonneg hs (show 0 ≤ 1-2*s by linarith)]
  calc
    _ ≤ 2*s := h2
    _ ≤ 2*(1/(400*r)) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
    _ = 1/(200*r) := by ring
    _ ≤ 1/(200*m) := div_le_div_of_nonneg_left (by norm_num)
      (show 0 < 200*m by positivity) (mul_le_mul_of_nonneg_left hmr (by norm_num))

/-- The finite recursion equals the exhaustive sum over vertex tuples. -/
theorem m33_walk_mass_eq_path_sum {X : Type*} [Fintype X]
    (edge : X → X → ℝ) : ∀ n x,
    m33WalkMass (Finset.univ : Finset X) edge n x =
      ∑ f : Fin n → X, m33PathWeight edge n x f := by
  classical
  intro n
  induction n with
  | zero => intro x; simp [m33WalkMass,m33PathWeight]
  | succ n ih =>
    intro x
    rw [m33WalkMass]
    simp_rw [ih,Finset.mul_sum]
    rw [← Fintype.sum_prod_type' (fun y f => edge x y * m33PathWeight edge n y f)]
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    calc
      _ = ∑ p : X × (Fin n → X), m33PathWeight edge (n+1) x (e p) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [e,m33PathWeight,Fin.consEquiv]
      _ = _ := e.sum_comp _

/-- Every selected family of length-n paths has its actual weight bounded
by the full finite recursion. Nonnegative weights are essential. -/
theorem m33_selected_path_mass_le {X : Type*} [Fintype X]
    (edge : X → X → ℝ) (hpos : ∀ x y, 0 ≤ edge x y)
    (n : ℕ) (x : X) (paths : Finset (Fin n → X)) :
    (∑ f ∈ paths, m33PathWeight edge n x f) ≤
      m33WalkMass (Finset.univ : Finset X) edge n x := by
  classical
  have hw : ∀ k y (f : Fin k → X), 0 ≤ m33PathWeight edge k y f := by
    intro k
    induction k with
    | zero => intro y f; simp [m33PathWeight]
    | succ k ih =>
      intro y f
      exact mul_nonneg (hpos y (f 0)) (ih (f 0) (fun i => f i.succ))
  rw [m33_walk_mass_eq_path_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ paths)
    (fun f _ _ => hw n x f)

/-- Entirely finite rational-tail bound, avoiding an improper integral.
The weaker factor 4 rather than 2 is paid by a slightly stronger integer
power budget below. -/
theorem m33_rational_tail_finite (l N : ℕ) :
    (∑ j ∈ Finset.range N, (1:ℝ)/((j:ℝ)+2)^(l+2)) ≤ 1/(2:ℝ)^l := by
  have htel : (∑ j ∈ Finset.range N,
      ((1:ℝ)/((j:ℝ)+1)-1/((j:ℝ)+2))) = 1-1/((N:ℝ)+1) := by
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc
    _ ≤ ∑ j ∈ Finset.range N,
        (1/(2:ℝ)^l)*((1:ℝ)/((j:ℝ)+1)-1/((j:ℝ)+2)) := by
      apply Finset.sum_le_sum
      intro j hj
      let a : ℝ := (j:ℝ)+2
      have ha : 2 ≤ a := by dsimp [a]; linarith [show 0 ≤ (j:ℝ) by positivity]
      have ha1 : 0 < a-1 := by linarith
      have ha0 : 0 < a := by linarith
      have hp : (2:ℝ)^l ≤ a^l := pow_le_pow_left₀ (by norm_num) ha l
      have hden : (2:ℝ)^l*a*(a-1) ≤ a^(l+2) := calc
        _ ≤ a^l*a*(a-1) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp ha0.le) ha1.le
        _ ≤ a^l*a*a := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by rw [pow_add,pow_two]; ring
      have hprev : a-1 = (j:ℝ)+1 := by dsimp [a]; ring
      rw [← hprev]
      change (1:ℝ)/a^(l+2) ≤ (1/(2:ℝ)^l)*(1/(a-1)-1/a)
      have hdiv := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)
        (show 0 < (2:ℝ)^l*a*(a-1) by positivity) hden
      calc
        _ ≤ 1/((2:ℝ)^l*a*(a-1)) := hdiv
        _ = _ := by
          field_simp [ha0.ne',ha1.ne']
          ring
    _ = (1/(2:ℝ)^l)*(1-1/((N:ℝ)+1)) := by rw [← Finset.mul_sum,htel]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (sub_le_self (1:ℝ) (show (0:ℝ) ≤ 1/((N:ℝ)+1) by positivity))
        (show 0 ≤ (1:ℝ)/2^l by positivity)

/-- Small fixed base plus an elementary polynomial-growth induction.
Avoid computing 2^4999 or a large binomial coefficient in Lean. -/
theorem m33_pow_two_dominates (k : ℕ) (hk : 64 ≤ k) :
    1600*(2*k+3)^4 ≤ 2^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hl : 8*(2*(64+(j+1))+3) ≤ 9*(2*(64+j)+3) := by omega
    have hp := Nat.pow_le_pow_left hl 4
    rw [mul_pow,mul_pow] at hp
    norm_num at hp
    have hstep : (2*(64+(j+1))+3)^4 ≤ 2*(2*(64+j)+3)^4 := by omega
    calc
      _ ≤ 1600*(2*(2*(64+j)+3)^4) := Nat.mul_le_mul_left _ hstep
      _ = (1600*(2*(64+j)+3)^4)*2 := by ring
      _ ≤ 2^(64+j)*2 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [← pow_succ, Nat.add_assoc]

/-- Actual rank range of M32, with the stronger factor 1600 for the
finite telescoping rational tail. -/
theorem m33_large_rank_power (r : ℕ) (hr : 10000 ≤ r) :
    1600*r^4 ≤ 2^(r/2-1) := by
  let k := r/2-1
  have hk : 64 ≤ k := by dsimp [k]; omega
  have hrk : r ≤ 2*k+3 := by dsimp [k]; omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrk 4)).trans
    (m33_pow_two_dominates k hk)

/-- The selected finite family can be partitioned by its nonempty path
length; all its weights are paid by the full finite walk recursion. The
actual endpoint injection supplies the receipt hprice. -/
theorem m33_finite_path_receipt {J X : Type*} [Fintype X]
    (u : Finset J) (weight : J → ℝ) (edge : X → X → ℝ)
    (s : ℝ) (hs : 0 ≤ s) (h1 : s < 1)
    (hpos : ∀ x y, 0 ≤ edge x y)
    (hrow : ∀ x, (∑ y : X, edge x y) ≤ s)
    (N : ℕ) (x : X) (paths : ∀ n : ℕ, Finset (Fin (n+1) → X))
    (hprice : (∑ j ∈ u, weight j) ≤
      ∑ n ∈ Finset.range N, ∑ f ∈ paths n, m33PathWeight edge (n+1) x f) :
    (∑ j ∈ u, weight j) ≤ s/(1-s) := by
  calc
    _ ≤ _ := hprice
    _ ≤ ∑ n ∈ Finset.range N, m33WalkMass (Finset.univ : Finset X) edge (n+1) x :=
      Finset.sum_le_sum (fun n _ => m33_selected_path_mass_le edge hpos (n+1) x (paths n))
    _ ≤ _ := m33_walk_tail_bound Finset.univ edge s hs h1 hpos hrow N x

/-- Turn bounds for every finite partial sum into the exact HasSum required
by M33ActualArrow. No rearrangement of a conditionally convergent series. -/
theorem m33_hasSum_of_finite_bound {J : Type*} (weight : J → ℝ) (B : ℝ)
    (hw : ∀ j, 0 ≤ weight j)
    (h : ∀ u : Finset J, (∑ j ∈ u, weight j) ≤ B) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ B ∧ HasSum weight δ := by
  have hs : Summable weight := summable_of_sum_le hw h
  exact ⟨∑' j, weight j, tsum_nonneg hw, Real.tsum_le_of_sum_le hw h, hs.hasSum⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
