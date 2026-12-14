import Zeta23.Step4Compression.Native.S5.LocalRamp
import Zeta23.Step4Compression.Native.S5.MobiusFactorization
import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.Step4Compression.Common.Displacement
import Zeta23.Step4Compression.Common.RateLemmas

noncomputable section
open Real Set Filter Finset
open scoped Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Zeta23.CCM Zeta23.OPICAFollowup
open Zeta23.Step4Compression.Native.S5 Zeta23.Step4Compression.Native.S5Prefix
open Zeta23.Step4Compression.Common
namespace Zeta23.Step4Compression.Native.DirectSampling

/-- N04: the exact original finite arithmetic source factorization.
Unlike the Green history, this uses the compact signed source itself.
All reindexing is over the bounded divisor triangle. -/
theorem native_field_mobius_factorization (d : ℕ) (T t : ℝ) (ht : t≤T) :
    primeFieldFamily d t =
      ∑ m ∈ Icc 1 (nativeHistoryCutoff UniversalSinc.fixedScale T),
        ∑ k ∈ Icc 1 (nativeHistoryCutoff UniversalSinc.fixedScale T / m),
          (ArithmeticFunction.moebius m:ℝ)*log (k:ℝ) /
            sqrt ((m*k:ℕ):ℝ)*sourceOrderFamily d (t-log ((m*k:ℕ):ℝ)) := by
  rw [prime_field_history_Icc d T t ht,← finite_divisor_triangle]
  apply Finset.sum_congr rfl
  intro n hn
  change ArithmeticFunction.vonMangoldt n / sqrt (n:ℝ) *
    sourceOrderFamily d (t-log n)=_
  rw [vonMangoldt_eq_mobius_antidiagonal,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  simp [he]

/-- Conditional N09 receiver on the exact existing maximum-prefix observable.
The missing lower-rate theorem is an explicit premise; this does not
supply N07, N08 or an independent contraction. -/
theorem rh_of_fixed_cutoff_prefix_contraction_of_lower_rate (α θ : ℝ)
    (_hα0 : 0<α) (_hα1 : α<1) (_hθ0 : 0≤θ) (hθ : θ<1)
    (hl : ∀ ε>0, ∃ B : ℝ, ∀ X≥B,
      Zeta23.OPICATerminal.displacement-ε≤log (1+prefixMaxAll α X)/log X)
    (hu : maxContraction α θ) : RiemannHypothesis := by
  have h := cofinal_upper_le_eventual_lower_limit
    (fun X=>log (1+prefixMaxAll α X)/log X)
    Zeta23.OPICATerminal.displacement (θ*Zeta23.OPICATerminal.displacement) hl
    (fun ε hε B=>by
      obtain ⟨X,hXB,_,hX⟩ := hu ε hε B
      exact ⟨X,hXB,hX⟩)
  exact displacement_zero_iff_stock_rh.mp
    (zero_of_strict_rate_contraction _ _ Zeta23.OPICATerminal.displacement_nonneg hθ h)

end Zeta23.Step4Compression.Native.DirectSampling
