import Zeta23.Step4Compression.Native.S5.Targets
import Zeta23.OPICARound6.PrimeDeficit.Source
import Zeta23.CCM.NativeIntegerPrimeSource

noncomputable section
open Set Filter Real Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Zeta23.Step4Compression.Common Zeta23.OPICARound6.PrimeDeficit
namespace Zeta23.Step4Compression.Native.S5

theorem green_weighted_ramp_term (n : ℕ) (t : ℝ)
    (hn : 0<n) (hnt : (n:ℝ) ≤ exp t) :
    (ArithmeticFunction.vonMangoldt n / sqrt (n:ℝ)) *
      causalGreenOne (t-log n) =
    exp (-t/2)*(ArithmeticFunction.vonMangoldt n*(exp t/(n:ℝ)-1)) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hl : log (n:ℝ) ≤ t := by
    have hh := Real.log_le_log hn0 hnt
    rwa [Real.log_exp] at hh
  have hs : sqrt (n:ℝ)=exp (log (n:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn0]
    congr 1; ring
  have hnexp : exp (log (n:ℝ))=(n:ℝ) := Real.exp_log hn0
  have hsp : 0<sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  rw [causalGreenOne,if_pos (sub_nonneg.mpr hl),hs]
  have hterm1 : exp ((t-log (n:ℝ))/2) =
      exp (t/2)/exp (log (n:ℝ)/2) := by
    rw [show (t-log (n:ℝ))/2=t/2-log (n:ℝ)/2 by ring,Real.exp_sub]
  have hterm2 : exp (-(t-log (n:ℝ))/2) =
      exp (-t/2)*exp (log (n:ℝ)/2) := by
    rw [show -(t-log (n:ℝ))/2=-t/2+log (n:ℝ)/2 by ring,Real.exp_add]
  have hsq : exp (log (n:ℝ)/2)^2=(n:ℝ) := by
    rw [pow_two,← Real.exp_add,show log (n:ℝ)/2+log (n:ℝ)/2=log (n:ℝ) by ring,hnexp]
  have hmul : exp (-t/2)*exp t=exp (t/2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hterm1,hterm2]
  field_simp [Real.exp_ne_zero,hn0.ne']
  have hneg : -(t/2) = -t/2 := by ring
  simp only [hneg, hsq, ← hmul]
  <;> ring

/-- Exact literal ramp expansion including n=1 and the inclusive floor seam. -/
theorem normalized_ramp_eq_green_sum (t : ℝ) :
    exp (-t/2)*literalG (exp t) =
      (∑ n ∈ Finset.Icc 1 (Nat.floor (exp t)),
        ArithmeticFunction.vonMangoldt n / sqrt (n:ℝ) *
          causalGreenOne (t-log n))+(1+Real.eulerMascheroniConstant-t)*exp (t/2) := by
  have hs : (∑ n ∈ Finset.Icc 1 (Nat.floor (exp t)),
      ArithmeticFunction.vonMangoldt n / sqrt (n:ℝ)*causalGreenOne (t-log n)) =
      exp (-t/2)*(∑ n ∈ Finset.Icc 1 (Nat.floor (exp t)),
        ArithmeticFunction.vonMangoldt n*(exp t/(n:ℝ)-1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : 0<n := (Finset.mem_Icc.mp hn).1
    exact green_weighted_ramp_term n t hn0
      ((Nat.le_floor_iff' hn0.ne').mp (Finset.mem_Icc.mp hn).2)
  rw [hs,literalG,Real.log_exp]
  have hmul : exp (-t/2)*exp t=exp (t/2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ = exp (-t/2)*(∑ n ∈ Finset.Icc 1 (Nat.floor (exp t)),
        ArithmeticFunction.vonMangoldt n*(exp t/(n:ℝ)-1))+
        (1+Real.eulerMascheroniConstant-t)*(exp (-t/2)*exp t) := by ring
    _ = _ := by rw [hmul]

/-- The arithmetic coefficient expansion is exactly the library's
Dirichlet-convolution identity, on the full divisor antidiagonal. -/
theorem vonMangoldt_eq_mobius_antidiagonal (n : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      ∑ p ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius p.1:ℝ)*Real.log p.2 := by
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt,ArithmeticFunction.mul_apply]
  simp [ArithmeticFunction.log_apply]

end Zeta23.Step4Compression.Native.S5
