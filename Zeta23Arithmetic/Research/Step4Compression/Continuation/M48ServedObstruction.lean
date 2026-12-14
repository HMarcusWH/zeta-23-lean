import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48UnmarkedScale
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedFixture
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! A served prime at order one. Its first unmarked collision alone exceeds
the entire ordinary logarithmic allowance. This tests the unmarked estimate
on actual admissible data, independently of any clearing matrix. -/
noncomputable section
open Finset Parameters Real
open scoped BigOperators Classical

namespace Data
variable {P : Parameters} (D : Data P)

/-- At order one every top collides already at the first positive exponent. -/
lemma collisionSum_ge_first_top_term {p : ℕ} [hp : Fact p.Prime] (ho : D.o₀ p = 1) :
    (D.tops.card : ℝ) * (D.a / (p : ℝ)) ≤ D.collisionSum p ∅ := by
  let F (τ : D.Φ) (e : ℕ) : ℝ := if D.IsCollision p ∅ τ e then D.a / (p : ℝ)^e else 0
  have hF (τ) (e) : 0 ≤ F τ e := by dsimp [F]; split <;> positivity
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hgeom : Summable (fun e : ℕ => D.a / (p : ℝ)^e) := by
    simp_rw [div_eq_mul_inv, ← inv_pow]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp')).mul_left _
  have hsum τ : Summable (F τ) := Summable.of_nonneg_of_le (hF τ)
    (fun e => by dsimp [F]; split <;> first | exact le_rfl | positivity) hgeom
  have oddOne : Odd (1 : ℕ) := ⟨0, rfl⟩
  calc
    _ = ∑ τ ∈ D.tops, D.a / (p : ℝ) := by simp
    _ ≤ ∑ τ ∈ D.tops, ∑' e, F τ e := Finset.sum_le_sum fun τ hτ => by
      have hc : D.IsCollision p ∅ τ 1 := by
        refine ⟨⟨by decide, Or.inl oddOne⟩, by simpa using hτ, ?_⟩
        simpa using (D.placeOfInt_mul_mem_tops_iff (p := p) oddOne τ hτ).2 (by simp [ho])
      simpa [F, hc] using (hsum τ).le_tsum 1 (fun e _ => hF τ e)
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun τ => tsum_nonneg (hF τ)

/-- A numerical consequence of the actual scale choices of any datum. -/
lemma logB_pow_fifty_le_m : D.logB ^ 50 ≤ (D.m : ℝ) := by
  have hpos : 0 < D.logB := HasLogBound.pos D
  calc
    _ = Real.exp (50 * Real.log D.logB) := by
      simpa [Real.log_pow] using (Real.exp_log (pow_pos hpos 50)).symm
    _ ≤ Real.exp (D.logX / 2) := Real.exp_le_exp.mpr (by linarith [D.scale.2.1])
    _ ≤ _ := D.m_mem.1

end Data

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open M48ServedFixture

private theorem served_d_prime : Nat.Prime 9239 := Nat.prime_def_le_sqrt.mpr
  ⟨by decide, fun k hlo hhi hdvd => trial_division_certificates.1 k hlo
    (by have := Nat.sqrt_lt.mpr (show 9239 < 97 * 97 by decide); omega)
    (Nat.mod_eq_zero_of_dvd hdvd)⟩

private theorem served_p_prime : Nat.Prime 535919 := Nat.prime_def_le_sqrt.mpr
  ⟨by decide, fun k hlo hhi hdvd => trial_division_certificates.2 k hlo
    (by have := Nat.sqrt_lt.mpr (show 535919 < 733 * 733 by decide); omega)
    (Nat.mod_eq_zero_of_dvd hdvd)⟩

def m48ServedParameters : Parameters :=
  ⟨18480, 9239, dvd_refl _, served_d_prime, by decide⟩

local instance : Fact (Nat.Prime 535919) := ⟨served_p_prime⟩

theorem m48_served_order (D : Data m48ServedParameters) : D.o₀ 535919 = 1 := by
  unfold Data.o₀
  apply orderOf_eq_one_iff.mpr
  apply Units.ext
  have hc : IsCoprime (-535919 : ℤ) (m48ServedParameters.N₀ : ℤ) :=
    ⟨1, 29, by norm_num [m48ServedParameters]⟩
  change (m48ServedParameters.placeClass
    (m48ServedParameters.N₀.dvd_mul_right (towerDeg D.s))
    (m48ServedParameters.placeOfInt D.s (-535919)) : ZMod m48ServedParameters.N₀) = 1
  rw [Parameters.placeClass_placeOfInt (P := m48ServedParameters) hc]
  change ((-535919 : ℤ) : ZMod 18480) = ((1 : ℤ) : ZMod 18480)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨29, by norm_num⟩

theorem m48_served_example (D : Data m48ServedParameters) :
    535919 ∈ D.nonsplitPrimes ∧ D.IsServed 535919 := by
  have hχ : chiK m48ServedParameters.d (535919 : ℕ) = -1 := by
    rw [chiK_eq_legendreSym]
    change @legendreSym 9239 ⟨served_d_prime⟩ 535919 = -1
    norm_num
  have hx : (535919 : ℝ) < D.x₁ := D.lt_of_hasLogBound
  have hm : 535920 < D.m := D.nat_lt_of_hasLogBound
  have hn : ¬ D.IsShortPrime 535919 := by
    rintro (ha | ha)
    · have h := Nat.le_of_dvd (by decide : 0 < 535919 - 1) ha
      omega
    · have h := Nat.le_of_dvd (by decide : 0 < 535919 + 1) ha
      omega
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hx), served_p_prime,
    by rw [hχ]; decide⟩, hχ, hn, ?_, ?_⟩
  · rw [m48_served_order D]
    exact ⟨0, rfl⟩
  · rw [m48_served_order D]
    exact Nat.clog_pos (by decide) (by omega)

/-- Even replacing the totient by its upper bound N₀ gives a strict
overrun of the global ordinary budget by the first collision alone. -/
theorem m48_served_scalar_collision_over_budget_pow_forty_one (D : Data m48ServedParameters) :
    D.logB ^ 41 * D.budget < (D.m : ℝ) * D.collisionSum 535919 ∅ := by
  have hL : 64 ≤ D.logB := D.le_of_hasLogBound
  have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hL 6
  have hc : (18480 * 535919 : ℝ) < D.logB ^ 6 := by norm_num at h6 ⊢; linarith
  have hm : 18480 * 535919 * D.logB ^ 44 < (D.m : ℝ) := calc
    _ < D.logB ^ 6 * D.logB ^ 44 := mul_lt_mul_of_pos_right hc (pow_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 64) hL) 44)
    _ = D.logB ^ 50 := by ring
    _ ≤ _ := D.logB_pow_fifty_le_m
  have ht : D.tops.card = towerDeg D.s := by simp [Data.tops, card_placeClass_eq]
  have hf : (D.f : ℝ) ≤ D.tops.card * (18480 : ℝ) := by
    rw [ht]
    change ((numInfPlaces (m48ServedParameters.E D.s) : ℕ) : ℝ) ≤ _
    rw [card_infinitePlace_E, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le 18480) (by positivity)
  have htpos : 0 < (D.tops.card : ℝ) := by rw [ht]; exact_mod_cast NeZero.pos (towerDeg D.s)
  have hapos : 0 < (D.a : ℝ) := Data.HasLogBound.pos D
  have hC := D.collisionSum_ge_first_top_term (m48_served_order D)
  calc
    _ = (D.f : ℝ) * D.a * D.logB ^ 44 := by unfold Data.budget; ring
    _ ≤ (D.tops.card * 18480 : ℝ) * D.a * D.logB ^ 44 := by gcongr
    _ < (D.m : ℝ) * (D.tops.card * (D.a / (535919 : ℝ))) := by
      have h := mul_lt_mul_of_pos_right hm (mul_pos htpos hapos)
      linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)

theorem m48_served_scalar_collision_over_budget (D : Data m48ServedParameters) :
    D.logB * D.budget < (D.m : ℝ) * D.collisionSum 535919 ∅ := by
  have oneL : 1 ≤ D.logB := D.le_of_hasLogBound
  have hL : D.logB ≤ D.logB ^ 41 := by
    simpa using (pow_le_pow_right₀ oneL (show 1 ≤ 41 by decide))
  exact (mul_le_mul_of_nonneg_right hL (Data.HasLogBound.pos D : 0 < D.budget).le).trans_lt
    (m48_served_scalar_collision_over_budget_pow_forty_one D)

private theorem served_log_ge_one : 1 ≤ Real.log 535919 :=
  (Real.le_log_iff_exp_le (by norm_num)).mpr
    (Real.exp_one_lt_three.le.trans (by norm_num))

/-- The selected unmarked exponent itself would overspend, even after its
opposite gain term has been cancelled in the ordinary squared-norm estimate. -/
theorem m48_served_unmarked_expense (D : Data m48ServedParameters) :
    D.logB * D.budget <
      2 * (D.gain 535919 + D.unmarkedScaleExponent 535919) * Real.log 535919 := by
  have hc := m48_served_scalar_collision_over_budget D
  have hL : 0 ≤ D.loss 535919 := (by positivity : 0 ≤
    D.f * D.logB ^ 2 * (D.a / (535919 : ℝ))).trans (D.le_loss 535919)
  have he : (D.m : ℝ) * D.collisionSum 535919 ∅ ≤
      D.gain 535919 + D.unmarkedScaleExponent 535919 := by
    unfold Data.unmarkedScaleExponent
    linarith [Int.le_ceil ((D.m : ℝ) * D.collisionSum 535919 ∅ + D.loss 535919 - D.gain 535919)]
  have hp : 0 ≤ D.logB * D.budget := by
    have := (Data.HasLogBound.pos D : 0 < D.logB)
    unfold Data.budget
    positivity
  calc
    _ < D.gain 535919 + D.unmarkedScaleExponent 535919 := hc.trans_le he
    _ ≤ (D.gain 535919 + D.unmarkedScaleExponent 535919) * (2 * Real.log 535919) :=
      le_mul_of_one_le_right (hp.trans (hc.le.trans he)) (by linarith [served_log_ge_one])
    _ = _ := by ring

/-- This actual served prime is outside the identity-matrix branch of the hybrid. -/
theorem m48_served_example_requires_retained_branch (D : Data m48ServedParameters) :
    ¬ D.isUnmarkedScalePrime 535919 := by
  rintro ⟨hp, h⟩
  have hc := m48_served_scalar_collision_over_budget D
  have hL : 0 ≤ D.loss 535919 := (by positivity : 0 ≤
    D.f * D.logB ^ 2 * (D.a / (535919 : ℝ))).trans (D.le_loss 535919)
  have bound := D.sum_allowedLoss_mul_log_le {535919}
  simp only [Finset.sum_singleton] at bound
  rw [Data.allowedLoss, if_pos hp] at bound
  have ls := mul_le_mul_of_nonneg_left served_log_ge_one
    (show 0 ≤ 3 * D.loss 535919 by positivity)
  have hB : 0 ≤ D.budget := by
    have := (Data.HasLogBound.pos D : 0 < D.logB)
    unfold Data.budget
    positivity
  have hlB : D.budget ≤ D.logB * D.budget :=
    le_mul_of_one_le_left hB (D.le_of_hasLogBound (F := 1))
  have hs : (D.m : ℝ) * D.collisionSum 535919 ∅ + D.loss 535919 - D.gain 535919 ≤
      3 * D.loss 535919 - D.gain 535919 := by
    have h' : (D.unmarkedScaleExponent 535919 : ℝ) ≤ D.retainedScaleExponent 535919 := by
      exact_mod_cast h
    apply (Int.le_ceil _).trans (h'.trans ?_)
    simpa only [Data.retainedScaleExponent, Data.allowedLoss, if_pos hp] using
      (Int.floor_le (3 * D.loss 535919 - D.gain 535919))
  have hprice : 3 * D.loss 535919 ≤ D.budget := by
    simpa only [mul_one] using ls.trans bound
  linarith only [hprice, hc, hs, hlB, hL]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
