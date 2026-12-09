import Zeta23.Step4Compression.Common.PivotDeterminantPrice

noncomputable section
open Finset Submodule
open scoped BigOperators
open Zeta23.Step4Compression.Common

namespace S4GenericSupportChecks

-- These are new literal consumers for generic support, not frozen S4 fixtures.
example {K V Gamma I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [DecidableEq I] (O : Subring K) (v : K → Gamma)
    (hn : ∀ a ≠ 0, v 0 < v a)
    (hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) (s : Finset I) :
    ∃ t ⊆ s, LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      span O (y '' (t : Set I)) ⊔ N = span O (y '' (s : Set I)) ⊔ N :=
  exists_irredundant_integral_span_mod O v hn hi y N s

example {K V Gamma I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [Fintype I] [DecidableEq I] (O : Subring K) (v : K → Gamma)
    (hn : ∀ a ≠ 0, v 0 < v a)
    (hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) :
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ b : t → O, (∀ i : t, b i • y i ∈ N) → ∃ A : Matrix I I O,
        A.det = ∏ j, b j ∧ ∀ i, ∑ j, A i j • y j ∈ N :=
  exists_quotient_pivot_matrix O v hn hi y N

example {O V I : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] (y : I → V) (N : Submodule O V) (t : Finset I)
    (B : Matrix t t O)
    (hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hc : ∀ i : t, ∑ j : t, B i j • y j ∈ N) :
    ∃ A : Matrix I I O, A.det = B.det ∧ ∀ i, ∑ j, A i j • y j ∈ N :=
  integral_span_recombination_matrix y N t B hs hc

example {K V Gamma I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [Fintype I] [DecidableEq I] (O : Subring K) (v : K → Gamma)
    (hn : ∀ a ≠ 0, v 0 < v a)
    (hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (y : I → V) (N : Submodule O V) :
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ B : Matrix t t O, (∀ i : t, ∑ j : t, B i j • y j ∈ N) →
        ∃ A : Matrix I I O, A.det = B.det ∧ ∀ i, ∑ j, A i j • y j ∈ N :=
  exists_quotient_pivot_recombination_matrix O v hn hi y N

example {O F : Type*} [CommRing O] [NormedField F] (sigma : O →+* F)
    (pi : O) (ell : ℝ) (hp : ‖sigma pi‖ = Real.exp (-ell)) (e : ℕ) :
    ‖sigma (pi ^ e)‖ = Real.exp (-((e : ℝ) * ell)) :=
  norm_map_pow_eq_exp_price sigma pi ell hp e

example {O V I F : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] [NormedField F] (sigma : O →+* F)
    (y : I → V) (N : Submodule O V) (t : Finset I) (b : t → O) (price : t → ℝ)
    (hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hc : ∀ j : t, b j • y j ∈ N)
    (hp : ∀ j, Real.exp (-price j) ≤ ‖sigma (b j)‖) :
    ∃ A : Matrix I I O, A.det = ∏ j, b j ∧
      Real.exp (-(∑ j, price j)) ≤ ‖sigma A.det‖ ∧
      ∀ i, ∑ j, A i j • y j ∈ N :=
  integral_span_clearing_matrix_price sigma y N t b price hs hc hp

example {O V I F : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] [NormedField F] (sigma : O →+* F)
    (pi : O) (ell : ℝ) (hp : ‖sigma pi‖ = Real.exp (-ell))
    (y : I → V) (N : Submodule O V) (t : Finset I) (e : t → ℕ)
    (hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hc : ∀ j : t, pi ^ e j • y j ∈ N) :
    ∃ A : Matrix I I O, A.det = pi ^ (∑ j, e j) ∧
      ‖sigma A.det‖ = Real.exp (-(((∑ j, e j : ℕ) : ℝ) * ell)) ∧
      ∀ i, ∑ j, A i j • y j ∈ N :=
  integral_span_clearing_matrix_pow_price sigma pi ell hp y N t e hs hc

example {K V Gamma I F : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder Gamma] [Fintype I] [DecidableEq I] [NormedField F]
    (O : Subring K) (v : K → Gamma) (hn : ∀ a ≠ 0, v 0 < v a)
    (hi : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (sigma : O →+* F) (pi : O) (ell : ℝ) (hp : ‖sigma pi‖ = Real.exp (-ell))
    (y : I → V) (N : Submodule O V) :
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ e : t → ℕ, (∀ i : t, pi ^ e i • y i ∈ N) → ∃ A : Matrix I I O,
        A.det = pi ^ (∑ j, e j) ∧
        ‖sigma A.det‖ = Real.exp (-(((∑ j, e j : ℕ) : ℝ) * ell)) ∧
        ∀ i, ∑ j, A i j • y j ∈ N :=
  exists_quotient_pivot_matrix_pow_price O v hn hi sigma pi ell hp y N

example {O V I F : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [Fintype I] [DecidableEq I] [NormedField F] (sigma : O →+* F)
    (y : I → V) (N : Submodule O V) (t : Finset I) (B : Matrix t t O) (price : ℝ)
    (hs : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hc : ∀ i : t, ∑ j : t, B i j • y j ∈ N)
    (hp : Real.exp (-price) ≤ ‖sigma B.det‖) :
    ∃ A : Matrix I I O, A.det = B.det ∧
      Real.exp (-price) ≤ ‖sigma A.det‖ ∧
      ∀ i, ∑ j, A i j • y j ∈ N :=
  integral_span_recombination_matrix_price sigma y N t B price hs hc hp

example {O F : Type*} [CommRing O] [NormedField F] (sigma : O →+* F)
    (pi : O) (ell : ℝ) (hp : ‖sigma pi‖ = Real.exp (-ell)) :
    ‖sigma (pi ^ (0 : ℕ))‖ = Real.exp 0 := by
  simpa using norm_map_pow_eq_exp_price sigma pi ell hp 0

example : ¬ ∃ price : ℝ, Real.exp (-price) ≤ 0 := by
  rintro ⟨price, h⟩
  exact not_le_of_gt (Real.exp_pos _) h

end S4GenericSupportChecks

#print axioms Zeta23.Step4Compression.Common.exists_irredundant_integral_span_mod
#print axioms Zeta23.Step4Compression.Common.exists_quotient_pivot_matrix
#print axioms Zeta23.Step4Compression.Common.integral_span_recombination_matrix
#print axioms Zeta23.Step4Compression.Common.exists_quotient_pivot_recombination_matrix
#print axioms Zeta23.Step4Compression.Common.norm_map_pow_eq_exp_price
#print axioms Zeta23.Step4Compression.Common.integral_span_clearing_matrix_price
#print axioms Zeta23.Step4Compression.Common.integral_span_clearing_matrix_pow_price
#print axioms Zeta23.Step4Compression.Common.exists_quotient_pivot_matrix_pow_price
#print axioms Zeta23.Step4Compression.Common.integral_span_recombination_matrix_price
