import Zeta23.Step4Compression.Native.S5Prefix.MertensBound

/-!
# Finite obstruction for S5.P11, equation (8), lower inequality

Additive research module for HMarcusWH/zeta-23-lean at
c5d71d97c666d04e58a57371be2f29f633045434. See the verification ledger for the import scope.

All bounds up to the last section are for an arbitrary real coefficient sequence.
The proof uses a fixed point inequality for E instead of iterating the halving step.
No theorem about the distribution of Möbius coefficients is assumed.
-/

open scoped BigOperators ArithmeticFunction.Moebius
open Zeta23.Step4Compression.Native.S5

noncomputable section

namespace Zeta23.Step4Compression.Native.S5Prefix.Obstruction

/-- A maximum over allowed integer endpoints, including the value zero. -/
def cap (p : ℕ → Prop) (U : ℝ) (f : ℕ → ℝ) : ℝ :=
  sSup (insert 0 {a : ℝ | ∃ u : ℕ, p u ∧ (u : ℝ) ≤ U ∧ a = f u})

private theorem cap_bdd (p : ℕ → Prop) (U : ℝ) (f : ℕ → ℝ) :
    BddAbove (insert 0 {a : ℝ | ∃ u : ℕ, p u ∧ (u : ℝ) ≤ U ∧ a = f u}) := by
  refine ⟨∑ i ∈ Finset.range (Nat.floor U + 1), |f i|, ?_⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨u, _, hu, rfl⟩
  · exact Finset.sum_nonneg fun i _ => abs_nonneg (f i)
  · have hm : u ∈ Finset.range (Nat.floor U + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu))
    exact (le_abs_self (f u)).trans (Finset.single_le_sum (fun i _ => abs_nonneg (f i)) hm)

private theorem cap_nonneg (p : ℕ → Prop) (U : ℝ) (f : ℕ → ℝ) :
    0 ≤ cap p U f :=
  le_csSup (cap_bdd p U f) (Set.mem_insert _ _)

private theorem cap_at (p : ℕ → Prop) (U : ℝ) (f : ℕ → ℝ) (u : ℕ)
    (hp : p u) (hu : (u : ℝ) ≤ U) : f u ≤ cap p U f :=
  le_csSup (cap_bdd p U f) (Set.mem_insert_of_mem _ ⟨u, hp, hu, rfl⟩)

theorem cap_empty (p : ℕ → Prop) (U : ℝ) (f : ℕ → ℝ)
    (hempty : ∀ u : ℕ, p u → ¬ (u : ℝ) ≤ U) : cap p U f = 0 := by
  apply le_antisymm _ (cap_nonneg p U f)
  unfold cap
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨u, hp, hu, _⟩
  · exact le_rfl
  · exact (hempty u hp hu).elim

/-- Inclusive cumulative sum. The coefficient at 0 cancels in all differences. -/
def sumTo (c : ℕ → ℝ) (u : ℕ) : ℝ := ∑ m ∈ Finset.range (u + 1), c m

def arc (c : ℕ → ℝ) (L : ℝ) (u : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (Nat.floor L + 1) u, c m

theorem arc_eq_sub (c : ℕ → ℝ) (L : ℝ) (u : ℕ) (h : L ≤ (u : ℝ)) :
    arc c L u = sumTo c u - sumTo c (Nat.floor L) := by
  unfold arc sumTo
  have interval : Finset.Icc (Nat.floor L + 1) u = Finset.Ico (Nat.floor L + 1) (u + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [interval, Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.floor_le_of_le h))]

def lower (X T : ℝ) (M k : ℕ) : ℝ := max (M : ℝ) (X / T ^ 2 / (k : ℝ))

def lastK (X : ℝ) (M : ℕ) : ℕ := Nat.floor (X / ((M + 1 : ℕ) : ℝ))

/-- The denominator is the square root of the real lower endpoint. -/
def B (c : ℕ → ℝ) (X T : ℝ) (M k : ℕ) : ℝ :=
  cap (fun u => lower X T M k ≤ (u : ℝ)) (X / (k : ℝ))
    (fun u => |arc c (lower X T M k) u|) / Real.sqrt (lower X T M k)

def Q (c : ℕ → ℝ) (X T : ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (lastK X M), (B c X T M k) ^ 2

def E (c : ℕ → ℝ) (X : ℝ) (M : ℕ) : ℝ :=
  cap (fun n => M < n) (X / 2) (fun n => |sumTo c n - sumTo c M| / (n : ℝ))

theorem E_at (c : ℕ → ℝ) (X : ℝ) (M n : ℕ) (hMn : M < n) (hnX : (n : ℝ) ≤ X / 2) :
    |sumTo c n - sumTo c M| / (n : ℝ) ≤ E c X M :=
  cap_at (fun i => M < i) (X / 2) (fun i => |sumTo c i - sumTo c M| / (i : ℝ)) n hMn hnX

private theorem Q_nonneg (c : ℕ → ℝ) (X T : ℝ) (M : ℕ) : 0 ≤ Q c X T M :=
  Finset.sum_nonneg fun k _ => sq_nonneg (B c X T M k)

/-- Integers in the real interval (v/2,v]. -/
def block (v : ℝ) : Finset ℕ := Finset.Ioc (Nat.floor (v / 2)) (Nat.floor v)

theorem block_card (v : ℝ) (hv : 2 ≤ v) : v / 4 ≤ ((block v).card : ℝ) := by
  have h2 : 2 ≤ Nat.floor v := Nat.le_floor (by simpa using hv)
  have ha : Nat.floor (v / 2) + Nat.floor (v / 2) ≤ Nat.floor v := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    linarith only [Nat.floor_le (show 0 ≤ v / 2 by linarith only [hv])]
  have hb : Nat.floor v + 1 ≤ 4 * (block v).card := by
    rw [block, Nat.card_Ioc]
    omega
  have hc : (Nat.floor v : ℝ) + 1 ≤ 4 * ((block v).card : ℝ) := by exact_mod_cast hb
  linarith only [hc, Nat.lt_floor_add_one v]

/-- Geometry of the block, including the rounded intermediate endpoint. -/
private theorem block_geometry (X T : ℝ) (M n k : ℕ)
    (hT : 4 ≤ T) (hM : 1 ≤ M) (hMn : M < n) (hnX : (n : ℝ) ≤ X / 2)
    (hk : k ∈ block (X / (n : ℝ))) :
    k ∈ Finset.Icc 2 (lastK X M) ∧
    lower X T M k ≤ ((max M (n / 2) : ℕ) : ℝ) ∧ (n : ℝ) ≤ X / (k : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hv : 2 ≤ X / (n : ℝ) := (le_div_iff₀ hn).mpr (by linarith only [hnX])
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
  have h1 : 1 ≤ Nat.floor (X / (n : ℝ) / 2) :=
    (Nat.one_le_floor_iff _).mpr (by linarith only [hv])
  have hk2 : 2 ≤ k := by omega
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkv : (k : ℝ) ≤ X / (n : ℝ) := (Nat.le_floor_iff' (by omega : k ≠ 0)).mp hhi
  have hkn : (k : ℝ) * n ≤ X := (le_div_iff₀ hn).mp hkv
  have hnu : (n : ℝ) ≤ X / (k : ℝ) :=
    (le_div_iff₀ hk0).mpr (by linarith only [hkn])
  have hK : k ≤ lastK X M := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < ((M + 1 : ℕ) : ℝ))).mpr
    have hcast : ((M + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show M + 1 ≤ n by omega)
    exact (mul_le_mul_of_nonneg_left hcast hk0.le).trans hkn
  have hlow : X / (n : ℝ) / 2 < k := Nat.lt_of_floor_lt hlo
  have hupper : X / (k : ℝ) ≤ 2 * n := by
    have hx : X < (2 * (k : ℝ)) * n :=
      (div_lt_iff₀ hn).mp (by linarith only [hlow])
    apply (div_le_iff₀ hk0).mpr
    linarith only [hx]
  let r := max M (n / 2)
  have hMr : (M : ℝ) ≤ r := by exact_mod_cast (show M ≤ r from le_max_left _ _)
  have hnr : (n : ℝ) ≤ 4 * (r : ℝ) := by
    have hnat : n ≤ 4 * r := by
      have h1r : M ≤ r := le_max_left _ _
      have h2r : n / 2 ≤ r := le_max_right _ _
      omega
    exact_mod_cast hnat
  have ht : 16 ≤ T ^ 2 := by nlinarith only [hT]
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  refine ⟨Finset.mem_Icc.mpr ⟨hk2, hK⟩, max_le hMr ?_, hnu⟩
  rw [div_right_comm]
  apply (div_le_iff₀ (by linarith only [ht] : 0 < T ^ 2)).mpr
  linarith only [hupper, hnr, hr0, mul_le_mul_of_nonneg_left ht hr0]

private theorem endpoint_bound (c : ℕ → ℝ) (X T : ℝ) (M k u : ℕ)
    (hM : 1 ≤ M) (hl : lower X T M k ≤ (u : ℝ)) (hu : (u : ℝ) ≤ X / (k : ℝ)) :
    |sumTo c u - sumTo c (Nat.floor (lower X T M k))| ≤
      B c X T M k * Real.sqrt (lower X T M k) := by
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hL0 : 0 < lower X T M k := hM0.trans_le (le_max_left _ _)
  unfold B
  rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hL0).ne', ← arc_eq_sub c _ _ hl]
  exact cap_at (fun i => lower X T M k ≤ (i : ℝ)) (X / (k : ℝ))
    (fun i => |arc c (lower X T M k) i|) u hl hu

/-- The same lower prefix cancels on subtraction. -/
private theorem one_cofactor (c : ℕ → ℝ) (X T : ℝ) (M k n r : ℕ)
    (hM : 1 ≤ M) (hrn : r ≤ n) (hl : lower X T M k ≤ (r : ℝ))
    (hu : (n : ℝ) ≤ X / (k : ℝ)) :
    |sumTo c n - sumTo c r| ^ 2 ≤ 4 * (n : ℝ) * (B c X T M k) ^ 2 := by
  let L := lower X T M k
  have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hLn : L ≤ (n : ℝ) := hl.trans hr
  have hL0 : 0 ≤ L := (Nat.cast_nonneg M).trans (le_max_left _ _)
  have hbound : |sumTo c n - sumTo c r| ≤ 2 * (B c X T M k * Real.sqrt L) := by
    rw [two_mul]
    calc
      _ = |(sumTo c n - sumTo c (Nat.floor L)) -
          (sumTo c r - sumTo c (Nat.floor L))| := by rw [sub_sub_sub_cancel_right]
      _ ≤ |sumTo c n - sumTo c (Nat.floor L)| + |sumTo c r - sumTo c (Nat.floor L)| :=
        abs_sub _ _
      _ ≤ _ := add_le_add (endpoint_bound c X T M k n hM hLn hu)
        (endpoint_bound c X T M k r hM hl (hr.trans hu))
  calc
    _ ≤ (2 * (B c X T M k * Real.sqrt L)) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hbound)).mpr hbound
    _ = 4 * L * (B c X T M k) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hL0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLn (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)

private theorem take_root (X y D q : ℝ) (hX : 0 < X) (hy : 0 < y)
    (hD : 0 ≤ D) (hq : 0 ≤ q) (h : X / y / 4 * D ^ 2 ≤ 4 * y * q) :
    D ≤ 4 * y * Real.sqrt (q / X) := by
  apply (sq_le_sq₀ hD (by positivity : 0 ≤ 4 * y * Real.sqrt (q / X))).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg hq hX.le), ← mul_div_assoc, le_div_iff₀ hX]
  calc
    D ^ 2 * X = D ^ 2 * (X / y * y) := by rw [div_mul_cancel₀ X hy.ne']
    _ = X / y / 4 * D ^ 2 * (4 * y) := by ring
    _ ≤ 4 * y * q * (4 * y) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem halving_bound (c : ℕ → ℝ) (X T : ℝ) (M n : ℕ)
    (hX : 0 < X) (hT : 4 ≤ T) (hM : 1 ≤ M) (hMn : M < n) (hnX : (n : ℝ) ≤ X / 2) :
    |sumTo c n - sumTo c (max M (n / 2))| ≤
      4 * (n : ℝ) * Real.sqrt (Q c X T M / X) := by
  let S := block (X / (n : ℝ))
  let r := max M (n / 2)
  let D := |sumTo c n - sumTo c r|
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hv : 2 ≤ X / (n : ℝ) := (le_div_iff₀ hn).mpr (by linarith only [hnX])
  have hrn : r ≤ n := max_le hMn.le (by omega)
  have hsub : S ⊆ Finset.Icc 2 (lastK X M) := by
    intro k hk
    exact (block_geometry X T M n k hT hM hMn hnX hk).1
  apply take_root X (n : ℝ) D (Q c X T M) hX hn (abs_nonneg _) (Q_nonneg _ _ _ _)
  calc
    _ ≤ (S.card : ℝ) * D ^ 2 :=
      mul_le_mul_of_nonneg_right (block_card _ hv) (sq_nonneg _)
    _ = ∑ _k ∈ S, D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, 4 * (n : ℝ) * (B c X T M k) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨_, hl, hu⟩ := block_geometry X T M n k hT hM hMn hnX hk
      exact one_cofactor c X T M k n r hM hrn hl hu
    _ = 4 * (n : ℝ) * (∑ k ∈ S, (B c X T M k) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (B c X T M k)))
      (by positivity)

/-- Absorb the contribution at the halved endpoint even if it is exactly M. -/
theorem E_le (c : ℕ → ℝ) (X T : ℝ) (M : ℕ) (hX : 0 < X) (hT : 4 ≤ T) (hM : 1 ≤ M) :
    E c X M ≤ 8 * Real.sqrt (Q c X T M / X) := by
  have hE : 0 ≤ E c X M := cap_nonneg _ _ _
  have h : E c X M ≤ 4 * Real.sqrt (Q c X T M / X) + E c X M / 2 := by
    unfold E cap
    apply csSup_le ⟨0, Set.mem_insert _ _⟩
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨n, hMn, hnX, rfl⟩
    · exact add_nonneg (by positivity) (div_nonneg hE (by norm_num : (0 : ℝ) ≤ 2))
    · change |sumTo c n - sumTo c M| / (n : ℝ) ≤
        4 * Real.sqrt (Q c X T M / X) + E c X M / 2
      have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      let r := max M (n / 2)
      have hrn : r ≤ n := max_le hMn.le (by omega)
      have hrM : M ≤ r := le_max_left _ _
      have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have hr0 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hrest : |sumTo c r - sumTo c M| ≤ E c X M * ((n : ℝ) / 2) := by
        by_cases heq : r = M
        · rw [heq, sub_self, abs_zero]
          exact mul_nonneg hE (by positivity)
        · have hhalf : 2 * r ≤ n := by
            dsimp [r] at heq ⊢
            omega
          have hhalf' : (2 : ℝ) * r ≤ n := by exact_mod_cast hhalf
          have hmem := E_at c X M r (by omega) (hr.trans hnX)
          exact ((div_le_iff₀ hr0).mp hmem).trans
            (mul_le_mul_of_nonneg_left (by linarith only [hhalf']) hE)
      have hstep : |sumTo c n - sumTo c r| ≤ 4 * (n : ℝ) * Real.sqrt (Q c X T M / X) :=
        halving_bound c X T M n hX hT hM hMn hnX
      apply (div_le_iff₀ hn).mpr
      calc
        _ = |(sumTo c n - sumTo c r) + (sumTo c r - sumTo c M)| := by
          rw [sub_add_sub_cancel]
        _ ≤ |sumTo c n - sumTo c r| + |sumTo c r - sumTo c M| := abs_add_le _ _
        _ ≤ _ := (add_le_add hstep hrest).trans_eq (by ring)
  linarith only [h]

/-- Equation (8), lower inequality. No restriction on the coefficients. -/
theorem finite_lower (c : ℕ → ℝ) (X T : ℝ) (M : ℕ)
    (hX : 0 < X) (hT : 4 ≤ T) (hM : 1 ≤ M) :
    X * E c X M ^ 2 / 64 ≤ Q c X T M := by
  have hE : 0 ≤ E c X M := cap_nonneg _ _ _
  have hs := (sq_le_sq₀ hE (by positivity : 0 ≤ 8 * Real.sqrt (Q c X T M / X))).mpr
    (E_le c X T M hX hT hM)
  calc
    _ ≤ X * (8 * Real.sqrt (Q c X T M / X)) ^ 2 / 64 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hX.le) (by norm_num)
    _ = Q c X T M / X * X := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Q_nonneg c X T M) hX.le)]
      ring
    _ = _ := div_mul_cancel₀ _ hX.ne'

/-! The pinned problem. All specializations below are definitional. -/

def mobiusE (α X : ℝ) : ℝ :=
  sSup (insert 0 {a : ℝ | ∃ n : ℕ, cutoff α X < n ∧ (n : ℝ) ≤ X / 2 ∧
    a = |mertensSum n - mertensSum (cutoff α X)| / (n : ℝ)})

theorem Q_mobius (α X : ℝ) :
    Q (fun m => (ArithmeticFunction.moebius m : ℝ)) X (Real.log X) (cutoff α X) =
      prefixQuad α X := rfl

theorem E_mobius (α X : ℝ) :
    E (fun m => (ArithmeticFunction.moebius m : ℝ)) X (cutoff α X) = mobiusE α X := rfl

theorem mobiusE_at (α X : ℝ) (n : ℕ) (hn : cutoff α X < n) (hnX : (n : ℝ) ≤ X / 2) :
    |mertensSum n - mertensSum (cutoff α X)| / (n : ℝ) ≤ mobiusE α X :=
  E_at (fun m => (ArithmeticFunction.moebius m : ℝ)) X (cutoff α X) n hn hnX

theorem prefixQuad_lower (α X : ℝ) (hα : α < 1) (hX : admissibleX X) :
    X * mobiusE α X ^ 2 / 64 ≤ prefixQuad α X := by
  have hX0 : 0 < X := (Real.exp_pos 4).trans_le hX.1
  have hT : 4 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (4 : ℝ)) hX.1
  have hM : 1 ≤ cutoff α X := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow (by linarith only [hX.2] : 1 ≤ firstScale X) (sub_nonneg.mpr hα.le))
  have h := finite_lower (fun m => (ArithmeticFunction.moebius m : ℝ))
    X (Real.log X) (cutoff α X) hX0 hT hM
  rw [Q_mobius α X, E_mobius α X] at h
  exact h

end Zeta23.Step4Compression.Native.S5Prefix.Obstruction

end
