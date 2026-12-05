import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.OPICAFollowup.NativeSourceFamily
import Zeta23.OPICARound6.PrimeDeficit.Source
import Zeta23.CCM.NativeIntegerPrimeSource

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Zeta23.CCM Zeta23.OPICAFollowup
open Zeta23.OPICARound6.PrimeDeficit
open Zeta23.Step4Compression.Native.S5
open Zeta23.Step4Compression.Native.S5Prefix
namespace Step4PR333Expected.NativeWindowJoin

/-- Literal source, not a surrogate; all real horizons. -/
def S501g : Prop :=
  ∀ t : ℝ, primeFieldFamily 0 t =
    ∫ v : ℝ, sourceOrderFamily 1 v *
      (exp (-(t-v)/2) * literalG (exp (t-v)))

/-- The window margin is exact, with both closed support endpoints. -/
def S503b : Prop :=
  ∀ (j : ℕ) (X t : ℝ), 1 ≤ j → admissibleX X →
    log (firstScale X) ≤ t - UniversalSinc.fixedScale →
    t + UniversalSinc.fixedScale ≤ log X →
    ∀ B : ℝ → ℝ, background j B →
      primeFieldFamily 0 t =
        ∫ v : ℝ, sourceOrderFamily j v * (localRamp j X (t-v) - B (t-v))

/-- N04: the literal finite history on the original source family, not a
Green-quotient substitute. The source horizon is fixed before t. -/
def N04 : Prop :=
  ∀ (d : ℕ) (T t : ℝ), t ≤ T →
    primeFieldFamily d t =
      ∑ m ∈ Finset.Icc 1 (nativeHistoryCutoff UniversalSinc.fixedScale T),
        ∑ k ∈ Finset.Icc 1 (nativeHistoryCutoff UniversalSinc.fixedScale T / m),
          (ArithmeticFunction.moebius m : ℝ) * log (k:ℝ) /
            sqrt ((m*k:ℕ):ℝ) * sourceOrderFamily d (t-log ((m*k:ℕ):ℝ))

/-- The N09 receiver only; the fixed-cutoff lower rate is an explicit premise. -/
def N09Conditional : Prop :=
  ∀ (α θ : ℝ), 0 < α → α < 1 → 0 ≤ θ → θ < 1 →
    (∀ ε > 0, ∃ B : ℝ, ∀ X ≥ B,
      Zeta23.OPICATerminal.displacement - ε ≤ log (1+prefixMaxAll α X)/log X) →
    maxContraction α θ → RiemannHypothesis

end Step4PR333Expected.NativeWindowJoin
