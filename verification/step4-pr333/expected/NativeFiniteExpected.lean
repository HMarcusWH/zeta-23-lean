import Zeta23.Step4Compression.Native.S5Prefix.Targets
import Zeta23.OPICAFollowup.NativeSourceFamily

noncomputable section
open Real MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Zeta23.Step4Compression.Native.S5 Zeta23.OPICAFollowup

namespace Step4PR333Expected.NativeFinite

def BackgroundCancellation : Prop :=
  ∀ (j : ℕ) (B : ℝ → ℝ), 1≤j → background j B → ∀ t : ℝ,
    (∫ v : ℝ, sourceOrderFamily j v * B (t-v))=0

def FiniteMobius : Prop :=
  ∀ (j : ℕ) (X t : ℝ),
    localRamp j X t =
      ∑ m ∈ Finset.Icc 1 (Nat.floor (exp t)),
        ∑ k ∈ Finset.Icc 1 (Nat.floor (exp t)/m),
          if firstScale X < ((m*k:ℕ):ℝ) then
            (ArithmeticFunction.moebius m:ℝ)*log (k:ℝ) /
              sqrt ((m*k:ℕ):ℝ)*green j (t-log ((m*k:ℕ):ℝ))
          else 0

def LocalContinuity : Prop :=
  ∀ (j : ℕ) (X : ℝ), 1≤j → 0<X →
    ContinuousOn (localRamp j X) (Iic (log X))

def LocalCost : Prop :=
  ∀ (j : ℕ) (X : ℝ), 1≤j → 0<X →
    (∀ B : ℝ→ℝ, background j B →
      IntegrableOn (fun t=>|localRamp j X t-B t|)
        (Icc (log (firstScale X)) (log X))) ∧
    0≤localQuotient j X ∧
    (∀ B : ℝ→ℝ, background j B →
      localQuotient j X ≤
      ∫ t in Icc (log (firstScale X)) (log X), |localRamp j X t-B t|) ∧
    ∀ ε>0, ∃ B : ℝ→ℝ, background j B ∧
      (∫ t in Icc (log (firstScale X)) (log X), |localRamp j X t-B t|) <
        localQuotient j X+ε

end Step4PR333Expected.NativeFinite
