import Zeta23.Step4Compression.Native.S5Prefix.Targets

noncomputable section
open Real Set MeasureTheory Finset
open scoped BigOperators ArithmeticFunction.Moebius
open Zeta23.Step4Compression.Native.S5 Zeta23.Step4Compression.Native.S5Prefix
namespace Step4PR333Expected.PrefixActual

def CofactorReindex : Prop :=
  ∀ (j : ℕ) (α X t : ℝ), 0<X → t≤log X →
    longMobius j α X t =
      ∑ k ∈ Icc 2 (cofactorCutoff α X), (log k / sqrt k) *
        ∑ m ∈ Icc (Nat.floor (lowerCutoff α X k)+1) (Nat.floor (exp t/k)),
          (ArithmeticFunction.moebius m:ℝ)*
            (green j (t-log ((m*k:ℕ):ℝ))/sqrt m)

def S5P03 : Prop :=
  ∀ (j : ℕ) (α X t : ℝ), 1≤j → 0<α → α<1 → admissibleX X →
    t∈Set.Icc (log (firstScale X)) (log X) →
    |longMobius j α X t|≤green j (log X-log (firstScale X))*
      ∑ k ∈ Icc 2 (cofactorCutoff α X), log k/sqrt k*normalizedPrefix α X k

def S5P04 : Prop :=
  ∀ (j : ℕ) (α X : ℝ), 1≤j → 0<α → α<1 → admissibleX X →
    longQuotient j α X≤(log X-log (firstScale X))*green j (log X-log (firstScale X))*
      sqrt (∑ k ∈ Icc 2 (cofactorCutoff α X),(log (k:ℝ))^2/k)*sqrt (prefixQuad α X)

def S5P05 : Prop :=
  ∀ (j : ℕ) (α X : ℝ), 1≤j → 0<α → α<1 → admissibleX X →
    longQuotient j α X≤2*(log X-log (firstScale X))*green j (log X-log (firstScale X))*
      log X*sqrt (cofactorCutoff α X)*prefixMaxAll α X ∧
    (cofactorCutoff α X:ℝ)≤X^α*(log X)^(2*(1-α))

end Step4PR333Expected.PrefixActual
