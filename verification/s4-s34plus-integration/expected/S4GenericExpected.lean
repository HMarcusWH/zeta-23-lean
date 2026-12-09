import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Field.Basic

/-! Independent literal descriptions of the nine existing generic contracts.
This module imports no Zeta23 implementation. It preserves arbitrary rings,
index types, empty families, and the original full-row matrix conclusion.
Prepared before any fresh compilation of the consolidation sources.
-/
noncomputable section
open Finset Submodule
open scoped BigOperators

namespace S4GenericExpected

def Irredundant : Prop :=
  ∀ {K V Gamma I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [DecidableEq I] (O : Subring K) (v : K → Gamma)
    (_hn : ∀ a ≠ 0, v 0 < v a)
    (_hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) (s : Finset I),
    ∃ t ⊆ s, LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      span O (y '' (t : Set I)) ⊔ N = span O (y '' (s : Set I)) ⊔ N

def QuotientMatrix : Prop :=
  ∀ {K V Gamma I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [Fintype I] [DecidableEq I] (O : Subring K) (v : K → Gamma)
    (_hn : ∀ a ≠ 0, v 0 < v a)
    (_hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V),
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ b : t → O, (∀ i : t, b i • y i ∈ N) → ∃ A : Matrix I I O,
        A.det = ∏ j, b j ∧ ∀ i, ∑ j, A i j • y j ∈ N

def Recombination : Prop :=
  ∀ {O V I : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] (y : I → V) (N : Submodule O V) (t : Finset I)
    (B : Matrix t t O)
    (_hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (_hc : ∀ i : t, ∑ j : t, B i j • y j ∈ N),
    ∃ A : Matrix I I O, A.det = B.det ∧ ∀ i, ∑ j, A i j • y j ∈ N

def QuotientRecombination : Prop :=
  ∀ {K V Gamma I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [Fintype I] [DecidableEq I] (O : Subring K) (v : K → Gamma)
    (_hn : ∀ a ≠ 0, v 0 < v a)
    (_hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V),
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ B : Matrix t t O, (∀ i : t, ∑ j : t, B i j • y j ∈ N) →
        ∃ A : Matrix I I O, A.det = B.det ∧ ∀ i, ∑ j, A i j • y j ∈ N

def PowerPrice : Prop :=
  ∀ {O F : Type*} [CommRing O] [NormedField F] (sigma : O →+* F)
    (pi : O) (ell : ℝ) (_hp : ‖sigma pi‖ = Real.exp (-ell)) (e : ℕ),
    ‖sigma (pi ^ e)‖ = Real.exp (-((e : ℝ) * ell))

def ClearingPrice : Prop :=
  ∀ {O V I F : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] [NormedField F] (sigma : O →+* F)
    (y : I → V) (N : Submodule O V) (t : Finset I) (b : t → O) (price : t → ℝ)
    (_hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (_hc : ∀ j : t, b j • y j ∈ N)
    (_hp : ∀ j, Real.exp (-price j) ≤ ‖sigma (b j)‖),
    ∃ A : Matrix I I O, A.det = ∏ j, b j ∧
      Real.exp (-(∑ j, price j)) ≤ ‖sigma A.det‖ ∧
      ∀ i, ∑ j, A i j • y j ∈ N

def ClearingPowerPrice : Prop :=
  ∀ {O V I F : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] [NormedField F] (sigma : O →+* F)
    (pi : O) (ell : ℝ) (_hp : ‖sigma pi‖ = Real.exp (-ell))
    (y : I → V) (N : Submodule O V) (t : Finset I) (e : t → ℕ)
    (_hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (_hc : ∀ j : t, pi ^ e j • y j ∈ N),
    ∃ A : Matrix I I O, A.det = pi ^ (∑ j, e j) ∧
      ‖sigma A.det‖ = Real.exp (-(((∑ j, e j : ℕ) : ℝ) * ell)) ∧
      ∀ i, ∑ j, A i j • y j ∈ N

def QuotientPowerPrice : Prop :=
  ∀ {K V Gamma I F : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [Fintype I] [DecidableEq I] [NormedField F]
    (O : Subring K) (v : K → Gamma) (_hn : ∀ a ≠ 0, v 0 < v a)
    (_hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (sigma : O →+* F) (pi : O) (ell : ℝ) (_hp : ‖sigma pi‖ = Real.exp (-ell))
    (y : I → V) (N : Submodule O V),
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ e : t → ℕ, (∀ i : t, pi ^ e i • y i ∈ N) → ∃ A : Matrix I I O,
        A.det = pi ^ (∑ j, e j) ∧
        ‖sigma A.det‖ = Real.exp (-(((∑ j, e j : ℕ) : ℝ) * ell)) ∧
        ∀ i, ∑ j, A i j • y j ∈ N

def RecombinationPrice : Prop :=
  ∀ {O V I F : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] [NormedField F] (sigma : O →+* F)
    (y : I → V) (N : Submodule O V) (t : Finset I) (B : Matrix t t O) (price : ℝ)
    (_hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (_hc : ∀ i : t, ∑ j : t, B i j • y j ∈ N)
    (_hp : Real.exp (-price) ≤ ‖sigma B.det‖),
    ∃ A : Matrix I I O, A.det = B.det ∧
      Real.exp (-price) ≤ ‖sigma A.det‖ ∧
      ∀ i, ∑ j, A i j • y j ∈ N

end S4GenericExpected
