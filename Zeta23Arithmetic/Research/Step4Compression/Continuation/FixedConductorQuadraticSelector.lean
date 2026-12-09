import Zeta23.Step4Compression.Analytic.GWIN.FixedConductorClasses
import Zeta23Arithmetic.Research.Step4Compression.Continuation.BoundaryPrimePopulation
import Zeta23.Step4Compression.Analytic.GWIN.FixedPrimeTail
import Zeta23.Step4Compression.Analytic.GWIN.M51PolarWindow

/-! Quadratic second-scale selection for the repository's two prime errors,
from weighted Chebyshev estimates at their fixed conductors.

For each fixed coprime M,d with d an odd prime, put q=Md and μ=1/φ(M).
Apply Thorner–Zaman, Corollary 1.4 and Remark 1.5, to the reduced residue
classes modulo q with a≡1 (mod M), weighted by 1−(a/d). The Chinese
remainder theorem identifies these classes with the units modulo d. Their
weights therefore sum to d−1 and their total density is μ. The prime
powers of exponent at least two contribute O(√x log² x) to the passage
from θ to ψ. The nonunit terms in the actual sum can only be powers of d,
with total weight at most log x. At fixed q an exceptional real zero β<1
contributes O_q(x^β). Consequently the normalized error is
O_q(exp(−c (log x)^(3/5)/(log log x)^(1/5))). Since 3/5>11/20 this
implies the specific count estimate below, including its factor (log x)⁻².
Koukoulopoulos, *Pretentious multiplicative functions and the prime number theorem for
arithmetic progressions*, Compositio Math. 149 (2013), Theorem 1.1, states
the required reduced-class result directly with von Mangoldt weights.
References: https://arxiv.org/abs/2108.10878 and https://dms.umontreal.ca/~koukoulo/documents/publications/pnt.pdf

There is also a classical check of the centering independent of M51. Write
B(t)=A(t)−μt, where A is the weighted partial sum. For z>0 the Dirichlet
series at 1+z is (1+z) times the integral of A(t)/t^(2+z) from 1 to
infinity. Its constant term as z tends to zero from above is
μ + ∫₁∞ B(t)/t² dt by dominated convergence. Character orthogonality and
the removal of the simple pole of the principal L-function express the
same constant as the sum of the twisted minus untwisted logarithmic
derivatives of entireL at 1, divided by φ(M). Subtracting μ gives precisely
the repository's real logDerivMean at 1. Thus the centered error is
−∫ₓ∞ B(t)/t² dt. The Lean proof below identifies the same center using
the already available diagonal signed window. The final selector takes the
standard prime number theorem in arithmetic progressions at two fixed moduli. -/

noncomputable section
open Real Set Filter Parameters
open Zeta23.Step4Compression.Analytic.GWIN
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- If all future values differ by at most a decaying envelope, a signed
diagonal window identifies the center in both directions. -/
theorem stretched_tail_of_diagonal_oscillation {R : ℝ → ℝ} (win : FixedPairWindow R R)
    (osc : ∀ᶠ v : ℝ in atTop, ∀ w ≥ v, |R (exp w) - R (exp v)| ≤ exp (-v^(11/20:ℝ))) :
    StretchedExponentialTail R := by
  refine ⟨1/2, by norm_num, ?_⟩
  have grow : Tendsto (fun v : ℝ => exp ((1/2:ℝ)*v^(11/20:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by norm_num))
  filter_upwards [win,osc,grow.eventually_ge_atTop 2,tendsto_exp_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with v hW hO hg h2 hv
  obtain ⟨w,hw,hU⟩ := hW 0 ⟨le_rfl,(exp_pos v).le⟩
  obtain ⟨z,hz,hD⟩ := hW 2 ⟨by norm_num,h2⟩
  have how := abs_le.mp (hO w hw.1)
  have hoz := abs_le.mp (hO z hz.1)
  have he : exp (-v) ≤ exp (-v^(11/20 : ℝ)) := by
    apply exp_le_exp.mpr
    exact neg_le_neg (by simpa using Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (11/20:ℝ) ≤ 1))
  have hab : |R (exp v)| ≤ 2*exp (-v^(11/20:ℝ)) := abs_le.mpr
    ⟨by linarith only [hoz.2,hD,he], by linarith only [how.1,hU,he]⟩
  apply hab.trans
  calc
    _ ≤ exp ((1/2:ℝ)*v^(11/20:ℝ))*exp (-v^(11/20:ℝ)) :=
      mul_le_mul_of_nonneg_right hg (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Weighted fixed-conductor PNT with enough logarithmic slack for Abel summation.
Here d is prime, d ≡ 7 mod 8 and gcd(d,M)=1 in the transfer below. Thorner and
Zaman, *Refinements to the prime number theorem for arithmetic progressions*,
Corollary 1.4 and Remark 1.5, give the classical input on each invertible
residue class modulo Md. -/
def FixedConductorPrimeCount (d M : ℕ) [Fact d.Prime] : Prop :=
  FixedConductorChebyshev
    (fun x => ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, lambdaClass d M k) (1/(M.totient:ℝ))

/-- Fixed-modulus PNT on reduced residue classes implies the actual count,
including prime powers divisible by d. -/
theorem fixed_conductor_prime_count_of_ap (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hc : M.Coprime d) (ap : FixedModulusAPVK (M*d)) :
    FixedConductorPrimeCount d M := by
  have hw := weighted_ap_count_of_vk d M (by omega) hc ap
  simpa only [FixedConductorPrimeCount,lambdaClass,chiK,ArithmeticFunction.vonMangoldt.residueClass,
    Set.indicator,Set.mem_ofPred_eq] using hw

/-- The diagonal signed-window theorem fixes the exact constant in primeError.
Only the supplied weighted Chebyshev estimate is needed for the rate. -/
theorem primeError_stretched_of_fixed_conductor_count (d M : ℕ) [Fact d.Prime] [NeZero M]
    (hd : d % 8 = 7) (hc : M.Coprime d) (count : FixedConductorPrimeCount d M) :
    StretchedExponentialTail (primeError d M) := by
  have polar := isPolar_primeError hd hc
  apply stretched_tail_of_diagonal_oscillation (m51_original_signed_window _ _ _ _ polar polar)
  apply oscillation_of_fixed_conductor_chebyshev count
  apply partial_sum_increments (lambdaClass d M) (1/(M.totient:ℝ)) (logDerivMean d M 1).re
  intro x hx
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using primeError_centered_integral d M x hx

/-- At the one predetermined time T² the two actual arithmetic error terms
have uniformly small absolute residual for all the allowed coefficients. -/
theorem quadratic_primeError_selector_of_fixed_conductor_counts (P : Parameters)
    (hN : FixedConductorPrimeCount P.d P.N₀) (h1 : FixedConductorPrimeCount P.d 1) :
    ∀ᶠ T : ℝ in atTop, T^2 ∈ Icc T (T^2) ∧ ∀ A ∈ Icc 0 (exp T),
      |primeError P.d P.N₀ (exp (T^2)) - A*primeError P.d 1 (exp (T^2))| ≤ exp (-T) :=
  deterministic_quadratic_selector_abs
    (primeError_stretched_of_fixed_conductor_count _ _ PrimeSevenModEight.mod_eight
      (P.coprime_N₁_d 0).coprime_mul_right hN)
    (primeError_stretched_of_fixed_conductor_count _ _ PrimeSevenModEight.mod_eight
      P.d.coprime_one_left h1)

/-- One standard PNT in progressions instance at each of the two moduli
suffices for the absolute quadratic selector on the actual arithmetic pair. -/
theorem quadratic_primeError_selector_of_ap_vk (P : Parameters)
    (level : FixedModulusAPVK (P.N₀*P.d)) (quadratic : FixedModulusAPVK P.d) :
    ∀ᶠ T : ℝ in atTop, T^2 ∈ Icc T (T^2) ∧ ∀ A ∈ Icc 0 (exp T),
      |primeError P.d P.N₀ (exp (T^2)) - A*primeError P.d 1 (exp (T^2))| ≤ exp (-T) :=
  quadratic_primeError_selector_of_fixed_conductor_counts P
    (fixed_conductor_prime_count_of_ap P.d P.N₀ PrimeSevenModEight.mod_eight
      (P.coprime_N₁_d 0).coprime_mul_right level)
    (fixed_conductor_prime_count_of_ap P.d 1 PrimeSevenModEight.mod_eight
      P.d.coprime_one_left (by simpa using quadratic))

end Zeta23Arithmetic.Research.Step4Compression.Continuation
