import Zeta23.Step4Compression.Native.RoughSurvivor.MaskDefinitions

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Zeta23.Step4Compression.Native.RoughSurvivor
namespace Step4PR333Expected.RoughArithmetic

def MaskMultiplicity : Prop :=
  ∀ y m n : ℕ, Nat.Coprime m n →
    roughMobius y (m*n)=roughMobius y m*roughMobius y n

def MaskSupport : Prop :=
  ∀ y n : ℕ, roughMobius y n≠0 ↔ roughLabel y n ∧ Squarefree n

def CommonDivisors : Prop :=
  ∀ N u v : ℕ, 0<u → u≤N →
    (∑ r ∈ Finset.range (N+1),
      if r∣u ∧ r∣v then (ArithmeticFunction.moebius r:ℝ) else 0) =
      if Nat.Coprime u v then 1 else 0

def CoprimePairs : Prop :=
  ∀ (s : Finset ℕ) (N : ℕ) (f : ℕ→ℝ),
    (∀ n∈s,0<n ∧ n≤N) →
    (∑ u ∈ s,∑ v ∈ s,if Nat.Coprime u v then f u*f v else 0)=
      ∑ r ∈ Finset.range (N+1), (ArithmeticFunction.moebius r:ℝ)*
        (∑ u ∈ s.filter (fun u=>r∣u),f u)^2

def PrimitiveProducts : Prop :=
  ∀ (s : Finset ℕ) (N y : ℕ), (∀ n∈s,n≤N) →
    (∑ u ∈ s,∑ v ∈ s,if Nat.Coprime u v then roughMobius y u*roughMobius y v else 0) =
      ∑ z ∈ Finset.range (N*N+1), roughMobius y z*
        ∑ u ∈ s,∑ v ∈ s,if Nat.Coprime u v ∧ u*v=z then (1:ℝ) else 0

end Step4PR333Expected.RoughArithmetic
