import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M54: source-independent algebra for the exact period factor and integer
hook estimate. These are candidate proofs, not compiler receipts. -/
noncomputable section
open Matrix Real
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The nonzero level index cancels before any division by the period coefficient.
The formula remains valid when β=0. -/
theorem m54_level_index_cancel (ν I a β c p : ℂ)
    (hν : ν ≠ 0) (hI : I ≠ 0)
    (h : I * ((ν*I)⁻¹ * a) = β * (p/c)) :
    a = ν*(β/c)*p := by
  calc
    a = ν*(I*((ν*I)⁻¹*a)) := by field_simp [hν,hI] <;> ring
    _ = ν*(β*(p/c)) := by rw [h]
    _ = ν*(β/c)*p := by simp only [div_eq_mul_inv]; ring

/-- Every ring automorphism fixes the integer matrix; it need not commute
with complex conjugation. This is a bilinear, not a Hermitian, identity. -/
theorem m54_int_bilinear_map {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix J I ℤ) (σ : ℂ ≃+* ℂ) (u : J → ℂ) (v : I → ℂ) :
    σ (u ⬝ᵥ (A.map (↑) *ᵥ v)) =
      (σ ∘ u) ⬝ᵥ (A.map (↑) *ᵥ (σ ∘ v)) := by
  simp [dotProduct, mulVec, Function.comp_def, Matrix.map_apply, map_sum, map_mul]

/-- Explicit payment of h ≤ (L^L)^3 from the source box size and log bounds. -/
theorem m54_hook_bound (L : ℕ) (H x b : ℝ)
    (hL : 0 < L) (hx : 2 ≤ x) (hb : 0 < b)
    (hH : H ≤ ((L:ℝ)^L)^3) (hbox : (L:ℝ) ≤ b*x^21)
    (hlog : log (L:ℝ) ≤ 2*b) : H ≤ exp (x^99*b^2) := by
  have hL0 : 0 < (L:ℝ) := by exact_mod_cast hL
  have hx0 : 0 ≤ x := by linarith
  have hp : (6:ℝ) ≤ x^78 := by
    have ht := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hx 78
    norm_num at ht
    linarith only [ht]
  have he : (((L:ℝ)^L)^3) = exp (3*(L:ℝ)*log (L:ℝ)) := by
    rw [← Real.exp_log (show 0 < ((L:ℝ)^L)^3 by positivity), Real.log_pow, Real.log_pow]
    congr 1 <;> norm_num <;> ring
  apply hH.trans
  rw [he]
  apply Real.exp_le_exp.mpr
  calc
    3*(L:ℝ)*log (L:ℝ) ≤ 3*(L:ℝ)*(2*b) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 3*(b*x^21)*(2*b) := by gcongr
    _ = 6*(x^21*b^2) := by ring
    _ ≤ x^78*(x^21*b^2) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = x^99*b^2 := by ring

/-- A fixed-pair self-test can be paid at every embedding using just the
actual bilinear identity. H and N must be real nonnegative integer casts
in the source specialization; here their norm bounds are explicit. -/
theorem m54_paid_self_test (S H N G P E : ℝ)
    (hS : 0 ≤ S) (hH0 : 0 ≤ H) (hN0 : 0 ≤ N)
    (hH : H ≤ exp G) (hN : N ≤ exp G)
    (heq : S = H*N*E)
    (hperiod : E ≤ exp P*sqrt S*exp (G/2)) :
    S ≤ exp (2*P+5*G) := by
  have h := mul_le_mul_of_nonneg_left hperiod (mul_nonneg hH0 hN0)
  have h' : S ≤ H*N*exp P*exp (G/2)*sqrt S := by nlinarith only [heq,h]
  let C := H*N*exp P*exp (G/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : (sqrt S)^2 = S := sq_sqrt hS
  have hs0 : 0 ≤ sqrt S := sqrt_nonneg S
  have hsC : sqrt S ≤ C := by
    by_contra! hbad
    have hpos : 0 < sqrt S := lt_of_le_of_lt hC hbad
    have hdiff := mul_pos (sub_pos.mpr hbad) hpos
    change S ≤ C*sqrt S at h'
    nlinarith only [hs,h',hdiff]
  have hC' : C ≤ exp (P+5*G/2) := calc
    _ ≤ exp G*exp G*exp P*exp (G/2) := by dsimp [C]; gcongr
    _ = _ := by rw [← exp_add,← exp_add,← exp_add]; congr 1; ring
  calc
    S = (sqrt S)^2 := hs.symm
    _ ≤ (exp (P+5*G/2))^2 := pow_le_pow_left₀ hs0 (hsC.trans hC') 2
    _ = exp (2*P+5*G) := by rw [← Real.exp_nat_mul]; congr 1; norm_num <;> ring

/-- The actual scale gap already pays 4 x^200 using x^202, with
no moving real-power exponent. ρ=202/10^12 is exact. -/
theorem m54_clock_price (X ell : ℝ) (hx : 2 ≤ exp X)
    (hscale : (1000000000000:ℝ)*X ≤ ell) :
    4*(exp X)^200*(exp ell)^2 ≤
      (exp ell)^2*exp ((202/1000000000000:ℝ)*ell) := by
  have h4 : (4:ℝ) ≤ (exp X)^2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) hx 2
    norm_num at h
    exact h
  have hc : 202*X ≤ (202/1000000000000:ℝ)*ell := by
    linarith only [hscale]
  calc
    _ ≤ (exp X)^2*(exp X)^200*(exp ell)^2 := by gcongr
    _ = (exp X)^202*(exp ell)^2 := by ring
    _ = exp (202*X)*(exp ell)^2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ exp ((202/1000000000000:ℝ)*ell)*(exp ell)^2 :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) (by positivity)
    _ = _ := by ring

end Zeta23Arithmetic.Research.Step4Compression.Continuation
