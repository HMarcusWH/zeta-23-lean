import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50Population
import Zeta23Arithmetic.New.ArithmeticOnly

/-! Attributed fixed-prime route. The source of the geometric one-sided
estimate is the Alpöge / Claude / Anthropic arithmetic theorem. Its use is
explicit here so an independent supplier can be checked separately. -/

noncomputable section
open Filter Real
open Zeta23.Step4Compression.Weighted.S1 Zeta23.Step4Compression.Weighted.S2
open Zeta23.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.Common

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

theorem tolerance_of_attributed_prime_estimate : AllowedToleranceUpper := by
  intro d hd s hs
  have hm := (ZMod.natCast_eq_natCast_iff (d:ℕ) 9239 18480).1 hd
  have hmod : (d:ℕ)%18480=9239 := by simpa [Nat.ModEq] using hm
  let P : Parameters := ⟨18480,d,dvd_refl _,d.2,by constructor <;> omega⟩
  let ε : ℝ := min (s/16) (1/200)
  have he : 0 < ε := lt_min (by positivity) (by norm_num)
  have he1 : ε < 1/100 := (min_le_right _ _).trans_lt (by norm_num)
  have hsmall : ε ≤ s/16 := min_le_left _ _
  have hu := eventually_primeError_le_rpow P (ε := ε) ⟨by positivity,he1⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ)] with x hx hx1
  exact hx.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num <;> linarith))

theorem population_via_attributed_prime_estimate :
    countRich_good_supplier_target ∧ countRich_good_supplier_null_sequence_target ∧
    selected_prime_cofinal_supplier_target ∧ selected_prime_pointwise_supplier_target :=
  m50_population_targets tolerance_of_attributed_prime_estimate

end Zeta23Arithmetic.Research.Step4Compression.Continuation
