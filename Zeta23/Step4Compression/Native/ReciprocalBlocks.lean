module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Reciprocal coefficient blocks

This module proves the discrete implications of the two analytic estimates
in the block criterion and a finite logarithmic corollary.
The analytic estimates for zeta are explicit assumptions.
The same coefficient sequence is used at every length and start.
-/

@[expose] public section

open Filter
open scoped Topology
noncomputable section

namespace ReciprocalBlocks

/-- Prefix energy. The zero-length prefix is included for convenience. -/
def energy (g : ℕ → ℂ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, ‖g j‖ ^ 2

def block (g : ℕ → ℂ) (n k : ℕ) : ℝ := ∑ j ∈ Finset.range k, ‖g (n + j)‖ ^ 2

theorem energy_add (g : ℕ → ℂ) (n k : ℕ) :
    energy g (n + k) = energy g n + block g n k :=
  Finset.sum_range_add (fun j => ‖g j‖ ^ 2) n k

theorem energy_mono (g : ℕ → ℂ) : Monotone (energy g) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold energy
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem energy_pos {g : ℕ → ℂ} (hg : g 0 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    0 < energy g n := by
  have h : 0 < energy g 1 := by
    simpa only [energy, Finset.sum_range_one] using pow_pos (norm_pos_iff.mpr hg) 2
  exact h.trans_le (energy_mono g hn)

theorem block_iff (g : ℕ → ℂ) (n k : ℕ) :
    block g n k ≤ energy g n ↔ energy g (n + k) ≤ 2 * energy g n := by
  rw [energy_add, two_mul, add_le_add_iff_left]

/-- Unbounded lengths. A single positive start, depending on the length,
is sufficient. The factor is fixed before the choice of length. -/
def Plateaus (C : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, ∃ n ≥ 1, C (n + k) ≤ D * C n

/-- The two-sided estimate after discarding an arbitrary finite prefix.
In the intended application q = r⁻² and d = 2m - 2. -/
def PoleGrowth (C : ℕ → ℝ) : Prop :=
  ∃ (q a b : ℝ) (d N : ℕ), 1 < q ∧ 0 < a ∧ 0 < b ∧
    ∀ n ≥ N, a * (n : ℝ)^d * q^n ≤ C n ∧ C n ≤ b * (n : ℝ)^d * q^n

/-- Cauchy's family of exponential upper bounds, allowing a different
constant and starting index for each base q. -/
def Subexponential (C : ℕ → ℝ) : Prop :=
  ∀ q : ℝ, 1 < q → ∃ (B : ℝ) (N : ℕ), ∀ n ≥ N, C n ≤ B * q ^ n

/-- No cancellation estimate is needed beyond the common two-sided bounds.
Every successful block of length k ≥ N satisfies a q^(k-N) ≤ D b, even if
its start precedes N. -/
theorem plateau_cost {C : ℕ → ℝ} (mono : Monotone C)
    {q a b D : ℝ} {d N : ℕ} (hq : 1 < q) (ha : 0 < a) (hD : 0 ≤ D)
    (bounds : ∀ n ≥ N, a * (n : ℝ)^d * q^n ≤ C n ∧ C n ≤ b * (n : ℝ)^d * q^n)
    {n k : ℕ} (hn : 1 ≤ n) (hk : N ≤ k) (pass : C (n + k) ≤ D * C n) :
    a * q ^ (k - N) ≤ D * b := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hs : 0 < ((n + N : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n + N by omega)
  have hc : 0 < ((n + N : ℕ) : ℝ)^d * q^(n + N) :=
    mul_pos (pow_pos hs _) (pow_pos hq0 _)
  have hp : ((n + N : ℕ) : ℝ)^d ≤ ((n + k : ℕ) : ℝ)^d :=
    pow_le_pow_left₀ hs.le (by exact_mod_cast Nat.add_le_add_left hk n) d
  apply (mul_le_mul_iff_left₀ hc).mp
  calc
    _ = a * ((n + N : ℕ) : ℝ)^d * q^(n + k) := by
      conv_rhs => rw [show n + k = n + N + (k - N) by omega, pow_add]
      ring
    _ ≤ a * ((n + k : ℕ) : ℝ)^d * q^(n + k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha.le) (pow_pos hq0 _).le
    _ ≤ C (n + k) := (bounds _ (by omega)).1
    _ ≤ D * C n := pass
    _ ≤ D * C (n + N) := mul_le_mul_of_nonneg_left (mono (by omega)) hD
    _ ≤ D * (b * ((n + N : ℕ) : ℝ)^d * q^(n + N)) :=
      mul_le_mul_of_nonneg_left (bounds _ (by omega)).2 hD
    _ = _ := by ring

theorem no_plateaus_of_poleGrowth {C : ℕ → ℝ} {D : ℝ}
    (mono : Monotone C) (hD : 0 ≤ D) (growth : PoleGrowth C) :
    ¬ Plateaus C D := by
  obtain ⟨q, a, b, d, N, hq, ha, _, bounds⟩ := growth
  obtain ⟨l, hl⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually (eventually_gt_atTop (D * b / a))).exists
  intro passes
  obtain ⟨k, hk, n, hn, pass⟩ := passes (N + l)
  have cost := plateau_cost mono hq ha hD bounds hn (show N ≤ k by omega) pass
  have hle : q^l ≤ q^(k - N) := pow_le_pow_right₀ hq.le (by omega)
  exact (not_lt_of_ge cost) ((div_lt_iff₀' ha).mp (hl.trans_le hle))

/-- The quantifier "one block at each length" is equivalent to unbounded
successful lengths for the same coefficients. -/
theorem plateaus_iff_all_blocks (g : ℕ → ℂ) :
    Plateaus (energy g) 2 ↔ ∀ k ≥ 1, ∃ n ≥ 1, block g n k ≤ energy g n := by
  constructor
  · intro hp k _
    obtain ⟨l, hl, n, hn, pass⟩ := hp k
    exact ⟨n, hn, (block_iff g n k).mpr ((energy_mono g (Nat.add_le_add_left hl n)).trans pass)⟩
  · intro h K
    obtain ⟨n, hn, hpass⟩ := h (K + 1) (by omega)
    exact ⟨K + 1, by omega, n, hn, (block_iff g n _).mp hpass⟩

/-- F and g are linked by the supplied pole estimate. In particular that
estimate is needed only if some interior zero exists. -/
theorem no_interior_zero (F : ℂ → ℂ) (g : ℕ → ℂ)
    (obstruction : (∃ z, ‖z‖ < 1 ∧ F z = 0) → PoleGrowth (energy g))
    (passes : Plateaus (energy g) 2) :
    ∀ z, ‖z‖ < 1 → F z ≠ 0 := by
  intro z hz hzero
  exact no_plateaus_of_poleGrowth (energy_mono g) (by norm_num : (0 : ℝ) ≤ 2)
    (obstruction ⟨z, hz, hzero⟩) passes


/-- If every step strictly exceeds the fixed factor then so does the
entire nonempty chain, measured against the corresponding power. -/
theorem failed_chain {C : ℕ → ℝ} {D : ℝ} (hD : 0 < D) (s k : ℕ)
    (m : ℕ) (fail : ∀ i ≤ m, D * C (s + i * k) < C (s + (i + 1) * k)) :
    D ^ (m + 1) * C s < C (s + (m + 1) * k) := by
  induction m with
  | zero => simpa using fail 0 le_rfl
  | succ m ih =>
    have prev := ih (fun i hi => fail i (Nat.le_succ_of_le hi))
    calc
      _ = D * (D^(m + 1) * C s) := by rw [pow_succ', mul_assoc]
      _ < D * C (s + (m + 1) * k) := mul_lt_mul_of_pos_left prev hD
      _ < _ := fail (m + 1) le_rfl

/-- A single finite endpoint bound gives one successful step along a grid. -/
theorem grid_step {C : ℕ → ℝ} {D : ℝ} (hD : 0 < D) {s k m : ℕ} (hm : 1 ≤ m)
    (bound : C (s + m * k) ≤ D ^ m * C s) :
    ∃ i < m, C (s + (i + 1) * k) ≤ D * C (s + i * k) := by
  cases m with
  | zero => omega
  | succ m =>
    by_contra! h
    exact (not_lt_of_ge bound) (failed_chain hD s k m (fun i hi => h i (Nat.lt_succ_iff.mpr hi)))

/-- The successful endpoint is shared by every shorter length.
The starts change with the length. -/
theorem simultaneous_grid {C : ℕ → ℝ} {D : ℝ} (hD : 0 < D) (mono : Monotone C)
    {s k m : ℕ} (hm : 1 ≤ m) (bound : C (s + m * k) ≤ D ^ m * C s) :
    ∃ j, 1 ≤ j ∧ j ≤ m ∧ ∀ l ≤ k,
      s ≤ s + j * k - l ∧ C (s + j * k) ≤ D * C (s + j * k - l) := by
  obtain ⟨i, hi, pass⟩ := grid_step hD hm bound
  refine ⟨i + 1, by omega, hi, ?_⟩
  intro l hl
  have h : s + i * k ≤ s + (i + 1) * k - l := by
    rw [Nat.succ_mul]
    omega
  exact ⟨le_trans (Nat.le_add_right _ _) h,
    le_trans pass (mul_le_mul_of_nonneg_left (mono h) hD.le)⟩

/-- Concrete grid of the numerical example. Only the endpoint estimate
is required. No zero verification is imported by this theorem. -/
theorem finite_blocks {g : ℕ → ℂ}
    (upper : energy g (1 + 10000000 * 300000000000000000000000) ≤
      (2 : ℝ) ^ 10000000 * energy g 1) :
    ∃ j, 1 ≤ j ∧ j ≤ 10000000 ∧ ∀ k ≤ 300000000000000000000000,
      ∃ n ≥ 1, n + k = 1 + j * 300000000000000000000000 ∧
        block g n k ≤ energy g n := by
  obtain ⟨j, hj, hj', h⟩ := simultaneous_grid (by norm_num : (0 : ℝ) < 2)
    (energy_mono g) (s := 1) (k := 300000000000000000000000)
    (show 1 ≤ 10000000 by decide) upper
  refine ⟨j, hj, hj', ?_⟩
  intro k hk
  obtain ⟨hn, hp⟩ := h k hk
  have he : 1 + j * 300000000000000000000000 - k + k =
      1 + j * 300000000000000000000000 := by omega
  refine ⟨_, hn, he, (block_iff g _ _).mpr ?_⟩
  rw [he]
  exact hp

/-- Choose a base above one whose k-th power is smaller than the desired gain. -/
theorem small_base {D : ℝ} (hD : 1 < D) (k : ℕ) :
    ∃ q : ℝ, 1 < q ∧ q ^ k < D := by
  have ht : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  obtain ⟨n, hn⟩ := ((ht.pow k).eventually (gt_mem_nhds (show (1 : ℝ) ^ k < D by simpa using hD))).exists
  exact ⟨1 + 1 / ((n : ℝ) + 1), lt_add_of_pos_right _ (by positivity), hn⟩

/-- The zero-free Cauchy estimate forces arbitrarily late successes, with
no predetermined dependence of the start on the block length. -/
theorem late_plateau {C : ℕ → ℝ} {D : ℝ}
    (hD : 1 < D) (pos : ∀ n ≥ 1, 0 < C n) (slow : Subexponential C)
    (k start : ℕ) :
    ∃ n ≥ start, 1 ≤ n ∧ C (n + k) ≤ D * C n := by
  obtain ⟨q, hq, hqk⟩ := small_base hD k
  obtain ⟨B, N, upper⟩ := slow q hq
  let s := start + N + 1
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hk : 0 < q ^ k := pow_pos hq0 _
  have hs : 0 < C s := pos s (by dsimp [s]; omega)
  have tend : Tendsto (fun m : ℕ => (D / q ^ k) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hk).mpr hqk)
  obtain ⟨m, hm, hbig⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (tend.eventually (eventually_ge_atTop (B * q^s / C s)))).exists
  have comparison : B * q ^ s * (q ^ k) ^ m ≤ D ^ m * C s := by
    rw [div_pow] at hbig
    exact (div_le_div_iff₀ hs (pow_pos hk m)).mp hbig
  have bound : C (s + m * k) ≤ D ^ m * C s := by
    refine le_trans (upper _ (by dsimp [s]; omega)) ?_
    rw [pow_add, Nat.mul_comm m k, pow_mul, ← mul_assoc]
    exact comparison
  obtain ⟨i, _, hi⟩ := grid_step (zero_lt_one.trans hD) hm bound
  refine ⟨s + i * k, by dsimp [s]; omega, by dsimp [s]; omega, ?_⟩
  rwa [Nat.succ_mul, ← Nat.add_assoc] at hi

theorem block_criterion (F : ℂ → ℂ) (g : ℕ → ℂ) (hg : g 0 ≠ 0)
    (obstruction : (∃ z, ‖z‖ < 1 ∧ F z = 0) → PoleGrowth (energy g))
    (cauchy : (∀ z, ‖z‖ < 1 → F z ≠ 0) → Subexponential (energy g)) :
    (∀ z, ‖z‖ < 1 → F z ≠ 0) ↔
      ∀ k ≥ 1, ∃ n ≥ 1, block g n k ≤ energy g n := by
  constructor
  · intro h k _
    obtain ⟨n, hn, _, pass⟩ := late_plateau (by norm_num : (1 : ℝ) < 2)
      (fun _ hn => energy_pos hg hn) (cauchy h) k 1
    exact ⟨n, hn, (block_iff g n k).mpr pass⟩
  · intro h
    exact no_interior_zero F g obstruction ((plateaus_iff_all_blocks g).mpr h)

theorem log_two_bounds : 68 / 100 ≤ Real.log 2 ∧ Real.log 2 ≤ 7 / 10 := by
  constructor
  · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ ≤ (49/50)^34)
    rw [Real.log_inv, Real.log_pow] at h
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 49/50)
    simp only [Nat.cast_ofNat] at h
    linarith
  · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≤ (101/100)^70)
    rw [Real.log_pow] at h
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101/100)
    simp only [Nat.cast_ofNat] at h
    linarith

theorem energy_log_to_power {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ}
    (h : Real.log y ≤ (m : ℝ) * Real.log 2 + Real.log x) :
    y ≤ 2 ^ m * x := by
  apply (Real.log_le_log_iff hy (mul_pos (pow_pos (by norm_num) _) hx)).mp
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow]
  exact h

def endpoint : ℕ := 1 + 10000000 * 300000000000000000000000

/-- Conservative roundings 73 and 43 suffice for the two logarithms. -/
theorem numerical_bound :
    20 * (endpoint : ℝ) / (3000000000000 : ℝ)^2 + 2 +
      2 * (23 + 15 * Real.log (2 * endpoint)) * Real.log (576 * Real.sqrt endpoint)
      ≤ 6770000 := by
  have he : (endpoint : ℝ) = 3000000000000000000000000000001 := by
    norm_num [endpoint]
  have h₂ := log_two_bounds.2
  have hx : Real.log (2 * endpoint) ≤ 73 := by
    have h := Real.log_le_log (by rw [he]; norm_num : (0 : ℝ) < 2 * endpoint)
      (by rw [he]; norm_num : (2 : ℝ) * endpoint ≤ 2^103)
    rw [Real.log_pow] at h
    simp only [Nat.cast_ofNat] at h
    linarith
  have hy : Real.log (576 * Real.sqrt endpoint) ≤ 43 := by
    have h₀ : Real.sqrt endpoint ≤ 2^51 := by
      rw [he, Real.sqrt_le_iff]
      norm_num
    have h := Real.log_le_log
      (by rw [he]; positivity : (0 : ℝ) < 576 * Real.sqrt endpoint)
      (show 576 * Real.sqrt endpoint ≤ 2^61 from
        le_trans (mul_le_mul_of_nonneg_left h₀ (by norm_num)) (by norm_num))
    rw [Real.log_pow] at h
    simp only [Nat.cast_ofNat] at h
    linarith
  have hx₀ : 0 ≤ Real.log (2 * endpoint) :=
    Real.log_nonneg (by rw [he]; norm_num)
  have hc : 0 ≤ 2 * (23 + 15 * Real.log (2 * endpoint)) := by positivity
  have hb : 2 * (23 + 15 * Real.log (2 * endpoint)) * Real.log (576 * Real.sqrt endpoint)
      ≤ 2 * (23 + 15 * 73) * 43 :=
    le_trans (mul_le_mul_of_nonneg_left hy hc)
      (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
  refine le_trans (add_le_add le_rfl hb) ?_
  rw [he]
  norm_num

/-- Single-endpoint reduction. The right-hand side of the logarithmic
inequality is the analytic input, with H = 3 · 10¹². -/
theorem finite_from_log_bound {g : ℕ → ℂ}
    (initial : 1 / 4 < energy g 1)
    (upper : Real.log (energy g endpoint) ≤
      20 * (endpoint : ℝ) / (3000000000000 : ℝ)^2 + 2 +
        2 * (23 + 15 * Real.log (2 * endpoint)) * Real.log (576 * Real.sqrt endpoint)) :
    ∃ j, 1 ≤ j ∧ j ≤ 10000000 ∧ ∀ k ≤ 300000000000000000000000,
      ∃ n ≥ 1, n + k = 1 + j * 300000000000000000000000 ∧
        block g n k ≤ energy g n := by
  have hi : 0 < energy g 1 := lt_trans (by norm_num) initial
  have h₁ : 0 < energy g endpoint :=
    lt_of_lt_of_le hi (energy_mono g (by unfold endpoint; omega))
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < (2^2)⁻¹)
    (le_trans (show (2^2 : ℝ)⁻¹ ≤ 1 / 4 by norm_num) initial.le)
  rw [Real.log_inv, Real.log_pow] at hl
  have hu := upper.trans numerical_bound
  apply finite_blocks
  apply energy_log_to_power hi h₁ (m := 10000000)
  simp only [Nat.cast_ofNat] at hl ⊢
  linarith [log_two_bounds.1]

end ReciprocalBlocks
