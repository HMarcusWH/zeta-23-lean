import Mathlib.Analysis.Normed.Field.Basic
import Zeta23.Step4Compression.Common.ValuationPivotMatrix
import Mathlib.Analysis.Complex.Exponential

/-! Supplementary expected statements transcribed from the S4 original literal consumers.
These definitions do not use candidate theorem declarations. This is a new
comparison fixture, not an original frozen S4 unit fixture. -/
noncomputable section
open Finset Submodule
open scoped BigOperators
namespace S4GenericIndependentExpected

def Expected0 : Prop :=
  ∀ {K V Gamma I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [DecidableEq I] (O : Subring K) (v : K → Gamma)
    (hn : ∀ a ≠ 0, v 0 < v a)
    (hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) (s : Finset I),
    ∃ t ⊆ s, LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      span O (y '' (t : Set I)) ⊔ N = span O (y '' (s : Set I)) ⊔ N

def Expected1 : Prop :=
  ∀ {K V Gamma I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [Fintype I] [DecidableEq I] (O : Subring K) (v : K → Gamma)
    (hn : ∀ a ≠ 0, v 0 < v a)
    (hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V),
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ b : t → O, (∀ i : t, b i • y i ∈ N) → ∃ A : Matrix I I O,
        A.det = ∏ j, b j ∧ ∀ i, ∑ j, A i j • y j ∈ N

def Expected2 : Prop :=
  ∀ {O V I : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] (y : I → V) (N : Submodule O V) (t : Finset I)
    (B : Matrix t t O)
    (hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hc : ∀ i : t, ∑ j : t, B i j • y j ∈ N),
    ∃ A : Matrix I I O, A.det = B.det ∧ ∀ i, ∑ j, A i j • y j ∈ N

def Expected3 : Prop :=
  ∀ {K V Gamma I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [Fintype I] [DecidableEq I] (O : Subring K) (v : K → Gamma)
    (hn : ∀ a ≠ 0, v 0 < v a)
    (hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V),
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ B : Matrix t t O, (∀ i : t, ∑ j : t, B i j • y j ∈ N) →
        ∃ A : Matrix I I O, A.det = B.det ∧ ∀ i, ∑ j, A i j • y j ∈ N

def Expected4 : Prop :=
  ∀ {O F : Type*} [CommRing O] [NormedField F] (sigma : O →+* F)
    (pi : O) (ell : ℝ) (hp : ‖sigma pi‖ = Real.exp (-ell)) (e : ℕ),
    ‖sigma (pi ^ e)‖ = Real.exp (-((e : ℝ) * ell))

def Expected5 : Prop :=
  ∀ {O V I F : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] [NormedField F] (sigma : O →+* F)
    (y : I → V) (N : Submodule O V) (t : Finset I) (b : t → O) (price : t → ℝ)
    (hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hc : ∀ j : t, b j • y j ∈ N)
    (hp : ∀ j, Real.exp (-price j) ≤ ‖sigma (b j)‖),
    ∃ A : Matrix I I O, A.det = ∏ j, b j ∧
      Real.exp (-(∑ j, price j)) ≤ ‖sigma A.det‖ ∧
      ∀ i, ∑ j, A i j • y j ∈ N

def Expected6 : Prop :=
  ∀ {O V I F : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] [NormedField F] (sigma : O →+* F)
    (pi : O) (ell : ℝ) (hp : ‖sigma pi‖ = Real.exp (-ell))
    (y : I → V) (N : Submodule O V) (t : Finset I) (e : t → ℕ)
    (hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hc : ∀ j : t, pi ^ e j • y j ∈ N),
    ∃ A : Matrix I I O, A.det = pi ^ (∑ j, e j) ∧
      ‖sigma A.det‖ = Real.exp (-(((∑ j, e j : ℕ) : ℝ) * ell)) ∧
      ∀ i, ∑ j, A i j • y j ∈ N

def Expected7 : Prop :=
  ∀ {K V Gamma I F : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [Fintype I] [DecidableEq I] [NormedField F]
    (O : Subring K) (v : K → Gamma) (hn : ∀ a ≠ 0, v 0 < v a)
    (hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (sigma : O →+* F) (pi : O) (ell : ℝ) (hp : ‖sigma pi‖ = Real.exp (-ell))
    (y : I → V) (N : Submodule O V),
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ e : t → ℕ, (∀ i : t, pi ^ e i • y i ∈ N) → ∃ A : Matrix I I O,
        A.det = pi ^ (∑ j, e j) ∧
        ‖sigma A.det‖ = Real.exp (-(((∑ j, e j : ℕ) : ℝ) * ell)) ∧
        ∀ i, ∑ j, A i j • y j ∈ N

def Expected8 : Prop :=
  ∀ {O V I F : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] [NormedField F] (sigma : O →+* F)
    (y : I → V) (N : Submodule O V) (t : Finset I) (B : Matrix t t O) (price : ℝ)
    (hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hc : ∀ i : t, ∑ j : t, B i j • y j ∈ N)
    (hp : Real.exp (-price) ≤ ‖sigma B.det‖),
    ∃ A : Matrix I I O, A.det = B.det ∧
      Real.exp (-price) ≤ ‖sigma A.det‖ ∧
      ∀ i, ∑ j, A i j • y j ∈ N

end S4GenericIndependentExpected
