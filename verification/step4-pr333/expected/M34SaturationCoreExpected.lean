import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34SaturationCoreDefs
import Zeta23Arithmetic.Lib.Weil.Construction.FiniteMultiplier
import Zeta23Arithmetic.Lib.General.LinearAlgebra.ColumnLattices

/-! Independent saturation and determinant-product obligations from M34. -/
open Matrix NumberField Module GeneralLinearGroup Valued WithZero WeilData
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Step4PR333Expected.M34SaturationCore

def DiagonalSaturates : Prop := ∀ {K n : Type} [Field K] [Fintype n] (O : Subring K) (d : n → Kˣ),
    (∀ i, (d i).1 ∈ O ∨ ((d i)⁻¹).1 ∈ O) →
      Sat O.matrix (diagGL d) (diagGL fun i => m34SatUnit O (d i))

def TransportSaturation : Prop := ∀ {K n : Type} [Field K] [Fintype n]
    (O : Subring K) (d u k l : GL n K),
      Sat O.matrix d u → k ∈ intGL n O → l ∈ intGL n O → Sat O.matrix (k * d * l) (l⁻¹ * u)

def MultiplierDeterminants : Prop := ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    (g : Gf E n), ‖finMultiplier g‖ ^ 2 =
      (∏ᶠ w : FinPlace E, ‖((saturatingElem g.1).1.1.det) w‖)⁻¹

def FiniteIndexProduct : Prop := ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    (g : Gf E n) (S : Finset (FinPlace E)) (m : FinPlace E → ℕ),
      (∀ w ∉ S, m w = 0) →
      (∀ w : FinPlace E, v (((saturatingElem g.1).1.1.det) w) = WithZero.exp (-(m w : ℤ))) →
      ‖finMultiplier g‖ ^ 2 = ∏ w ∈ S, (w.q : ℝ) ^ m w

end Step4PR333Expected.M34SaturationCore
