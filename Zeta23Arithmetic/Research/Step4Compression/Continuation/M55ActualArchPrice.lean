import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55CountBudget

/-! Explicit actual caps from the pinned source. Candidate only. The
class-count proof is adapted from CrudeRows.lean:170–173, original
Alpöge / Claude / Anthropic, Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.
The tuple cap uses the exact residue-ring cardinality, including D.f. -/
noncomputable section
open Real Fintype Finset Data Parameters Space LevelPlaces
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P : Parameters} (D : Data P)

/-- The actual trivial-twist support cap. The log cost contains the
field-degree factor D.f in prod_q_chosenPlace. -/
theorem m55_actual_tuple_cap : (tupleBound (1:D.MFoldTwist):ℝ) ≤ exp (D.x^99*D.b^2) := by
  apply le_exp_of_log_le
  simp [Data.tupleBound, Real.log_pow, card_𝔪, prod_q_chosenPlace, twist_one_spec]
  exact D.le_of_hasLogBound

/-- The class count of every actual required chain stage. -/
theorem m55_actual_class_cap (z : Bool) (j : ℕ) (hj : j ≤ D.m) :
    (Nat.card (StdClasses (D.endLevel 1 z j)):ℝ) ≤ exp (D.x^99*D.b^2) := by
  choose a b _ using boxes_endWeightData_le (D:=D)
  exact (D.card_stdClasses_le_exp_mul_log (K := endLevel 1 z j) (1 * _) (a z hj)
    (by with_unfolding_all exact
      Modulus.principalLevel_le_levelOfSubgroup norm_mul_gProd_pow_mem_modulus)).trans
    (by simpa using D.le_of_hasLogBound)

/-- All the factors are paid on the same trace; no use of endPeriod_le. -/
theorem m55_arch_full_price_of_trace {Λ : GridDatum (1:D.MFoldTwist)} {y}
    (q : ℕ) (hq : q ≤ tupleBound (1:D.MFoldTwist) ^ (4*D.m+2*D.m*D.m))
    (a : Fin (D.M55TermCount 1 q) → ℂ) (ha : ∀ i, a i ∈ D.M55TerminalSet 1 y)
    (heq : endPeriod Λ y = ∑ i, a i) (σ : ℂ ≃+* ℂ) (B : Bool → ℝ)
    (hk : ∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) :
    ‖σ (endPeriod Λ y)‖ ≤ exp (25*D.x^100*D.b^2)*√(B false)*√(B true) := by
  let G := exp (D.x^99*D.b^2)
  let n := 4*D.m+2*D.m*D.m
  have hG : 0≤G := by dsimp [G]; positivity
  have hqG : (q:ℝ)≤G^n := calc
    _ ≤ (tupleBound (1:D.MFoldTwist):ℝ)^n := by dsimp [n]; exact_mod_cast hq
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) D.m55_actual_tuple_cap n
  have hcount := m55_actual_count_bound D 1 q n G hG hqG D.m55_actual_class_cap
  have hp := (D.m55_arch_of_fixed_trace q a ha heq σ B hk).2
  have hpaid := m55_paid_arch_count (D.M55TermCount 1 q) n D.m G (B false) (B true)
    _ hG hcount hp
  have hm : (D.m:ℝ)^2≤4*D.x := calc
    _ ≤ (2*exp (D.logX/2))^2 := pow_le_pow_left₀ (by positivity) D.m_mem.2 2
    _ = _ := by
      rw [mul_pow,← Real.exp_nat_mul]
      have he : (2:ℝ)*(D.logX/2)=D.logX := by ring
      norm_num [Data.x,he]
  have hx : 2≤D.x := D.le_of_hasLogBound
  have hb := m55_logarithmic_price D.m D.x D.b hx hm
  calc
    _ ≤ G^(n+4*D.m+2)*√(B false)*√(B true) := hpaid
    _ = G^(2*D.m*D.m+8*D.m+2)*√(B false)*√(B true) := by
      have he : n+4*D.m+2=2*D.m*D.m+8*D.m+2 := by dsimp [n]; ring
      rw [he]
    _ ≤ _ := by gcongr

end Data
