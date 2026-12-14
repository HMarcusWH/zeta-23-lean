import Zeta23.Step4Compression.Native.RoughSurvivor.MaskDefinitions
import Zeta23.Step4Compression.Native.SignedPair.FiniteGcd

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
namespace Zeta23.Step4Compression.Native.RoughSurvivor
open Zeta23.Step4Compression.Native.SignedPair

theorem rough_mobius_mul_of_coprime (y m n : ℕ) (h : Nat.Coprime m n) :
    roughMobius y (m*n)=roughMobius y m*roughMobius y n := by
  classical
  have hmu := ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
    ArithmeticFunction.isMultiplicative_moebius h
  have hlabel : roughLabel y (m*n)↔roughLabel y m∧roughLabel y n :=
    rough_product_iff y m n
  unfold roughMobius
  rw [hlabel,hmu,Int.cast_mul]
  by_cases hm : roughLabel y m <;> by_cases hn : roughLabel y n <;> simp [hm,hn]

theorem rough_mobius_support (y n : ℕ) :
    roughMobius y n≠0 ↔ roughLabel y n∧Squarefree n := by
  classical
  by_cases h : roughLabel y n
  · simp [roughMobius,h,ArithmeticFunction.moebius_ne_zero_iff_squarefree]
  · simp [roughMobius,h]

end Zeta23.Step4Compression.Native.RoughSurvivor
