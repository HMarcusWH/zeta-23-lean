import Zeta23.Step4Compression.Native.S5Prefix.Targets

/-! A bound for the actual moving cofactor intervals from a single
summatory Möbius estimate at the same horizon. -/

noncomputable section
open Real Set Filter
open scoped BigOperators
open Zeta23.Step4Compression.Native.S5

namespace Zeta23.Step4Compression.Native.S5Prefix

/-- Summatory Möbius function through the integer endpoint, inclusive. -/
def mertensSum (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (ArithmeticFunction.moebius m : ℝ)

theorem signedPrefix_eq_mertens_sub {L : ℝ} {u : ℕ} (h : L ≤ u) :
    signedPrefix L u = mertensSum u - mertensSum (Nat.floor L) := by
  unfold signedPrefix mertensSum
  have interval : Finset.Icc (Nat.floor L + 1) u = Finset.Ico (Nat.floor L + 1) (u + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [interval, Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.floor_le_of_le h))]

/-- The factor log X is uniform in the cutoff and cofactor. Only values of
the Mertens function through X are used, including the floored left endpoint. -/
theorem prefixMaxAll_le_of_mertens_bound (α X B : ℝ) (hX : admissibleX X)
    (hB : 0 ≤ B) (hM : ∀ n : ℕ, (n : ℝ) ≤ X → |mertensSum n| ≤ B * sqrt n) :
    prefixMaxAll α X ≤ 2 * B * log X := by
  have hX0 : 0 < X := (exp_pos _).trans_le hX.1
  have hlog : 0 < log X := log_pos ((one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le hX.1)
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | ⟨k, hk, _, rfl⟩
  · positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : 0 < (k : ℝ) := zero_lt_one.trans_le hk1
  let L := lowerCutoff α X k
  have hscale : X / k ≤ L * (log X)^2 := by
    have hg : (X / k) / (log X)^2 = firstScale X / k := by
      unfold firstScale
      rw [div_right_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hlog)).mp (hg.trans_le (le_max_right _ _))
  have hL : 0 < L := by
    apply pos_of_mul_pos_left ((div_pos hX0 hk0).trans_le hscale) (sq_nonneg _)
  have hsqrt : sqrt (X / k) ≤ sqrt L * log X := by
    simpa [Real.sqrt_mul hL.le, Real.sqrt_sq hlog.le] using Real.sqrt_le_sqrt hscale
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hL)).mpr
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | ⟨u, hlu, hux, rfl⟩
  · positivity
  have huX : (u : ℝ) ≤ X := hux.trans (div_le_self hX0.le hk1)
  have hfloor : (Nat.floor L : ℝ) ≤ u := (Nat.floor_le hL.le).trans hlu
  have hu := (hM u huX).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hux) hB)
  have hl := (hM (Nat.floor L) (hfloor.trans huX)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hfloor.trans hux)) hB)
  rw [signedPrefix_eq_mertens_sub hlu]
  calc
    _ ≤ |mertensSum u| + |mertensSum (Nat.floor L)| := abs_sub _ _
    _ ≤ B * sqrt (X / k) + B * sqrt (X / k) := add_le_add hu hl
    _ ≤ (2 * B) * (sqrt L * log X) := by
      rw [two_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsqrt hB) (mul_le_mul_of_nonneg_left hsqrt hB)
    _ = _ := by ring

/-- A cofinal estimate for Mertens sums supplies one horizon for all the
cutoffs. An arbitrarily small exponent absorbs the single logarithmic loss. -/
theorem cofinal_prefixMaxAll_of_mertens (b : ℝ)
    (hM : ∀ δ > 0, ∀ Y : ℝ, ∃ X ≥ Y, admissibleX X ∧ ∀ n : ℕ, (n : ℝ) ≤ X →
      |mertensSum n| ≤ X ^ (b + δ) * sqrt n) :
    ∀ ε > 0, ∀ Y : ℝ, ∃ X ≥ Y, admissibleX X ∧ ∀ α : ℝ,
      prefixMaxAll α X ≤ X ^ (b + ε) := by
  intro ε hε Y
  have hδ : 0 < ε / 2 := half_pos hε
  have little := (isLittleO_log_rpow_atTop hδ).bound (show 0 < (1/2 : ℝ) by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.1 little
  obtain ⟨X, hXY, adm, sums⟩ := hM (ε/2) hδ (max Y T)
  have hX : 1 < X := (one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)).trans_le adm.1
  have xpos := zero_lt_one.trans hX
  have log_bound := hT X ((le_max_right Y T).trans hXY)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (log_pos hX),
    abs_of_pos (rpow_pos_of_pos xpos _)] at log_bound
  refine ⟨X, (le_max_left Y T).trans hXY, adm, fun α => ?_⟩
  have hxpow := (rpow_pos_of_pos xpos (b + ε/2)).le
  calc
    _ ≤ 2 * X ^ (b + ε/2) * log X := prefixMaxAll_le_of_mertens_bound α X _ adm hxpow sums
    _ = X ^ (b + ε/2) * (2 * log X) := by ring
    _ ≤ X ^ (b + ε/2) * X ^ (ε/2) := mul_le_mul_of_nonneg_left (by linarith) hxpow
    _ = X ^ (b + ε) := by rw [← rpow_add xpos]; congr 1; ring

end Zeta23.Step4Compression.Native.S5Prefix
