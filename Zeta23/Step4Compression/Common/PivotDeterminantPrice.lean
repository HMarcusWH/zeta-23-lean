import Zeta23.Step4Compression.Common.ValuationQuotientPivots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-! Exact logarithmic prices for integral clearing matrices.

These are conditional finite-linear-algebra support lemmas. They do not
supply a local arithmetic bound or choose a common global normalization.
In the p-adic application `ell = Real.log p`; an exponent is multiplied by
`ell` before it is used as a logarithmic determinant price.
-/

noncomputable section
open Finset Submodule
open scoped BigOperators

namespace Zeta23.Step4Compression.Common

/-- A prime-power determinant has logarithmic price `e * ell` when the
norm of the prime is `exp (-ell)`. This includes exponent zero. -/
theorem norm_map_pow_eq_exp_price {O F : Type*} [CommRing O] [NormedField F]
    (sigma : O →+* F) (pi : O) (ell : ℝ)
    (hpi : ‖sigma pi‖ = Real.exp (-ell)) (e : ℕ) :
    ‖sigma (pi ^ e)‖ = Real.exp (-((e : ℝ) * ell)) := by
  rw [map_pow, norm_pow, hpi, ← Real.exp_nat_mul, mul_neg]

/-- Exact determinant factors retain their individual costs. No common
maximum exponent or number-of-input-rows surrogate enters the price. -/
theorem integral_span_clearing_matrix_price {O V I F : Type*} [CommRing O]
    [AddCommGroup V] [Module O V] [Fintype I] [DecidableEq I] [NormedField F]
    (sigma : O →+* F) (y : I → V) (N : Submodule O V) (t : Finset I)
    (b : t → O) (price : t → ℝ)
    (hspan : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hclear : ∀ j : t, b j • y j ∈ N)
    (hprice : ∀ j, Real.exp (-price j) ≤ ‖sigma (b j)‖) :
    ∃ A : Matrix I I O, A.det = ∏ j, b j ∧
      Real.exp (-(∑ j, price j)) ≤ ‖sigma A.det‖ ∧
      ∀ i, ∑ j, A i j • y j ∈ N := by
  obtain ⟨A, hdet, hrows⟩ := integral_span_clearing_matrix y N t b hspan hclear
  refine ⟨A, hdet, ?_, hrows⟩
  calc
    Real.exp (-(∑ j, price j)) = ∏ j, Real.exp (-price j) := by
      rw [← Real.exp_sum]
      simp
    _ ≤ ∏ j, ‖sigma (b j)‖ := Finset.prod_le_prod₀
      (fun j _ => (Real.exp_pos _).le) (fun j _ => hprice j)
    _ = ‖sigma A.det‖ := by rw [hdet, map_prod, norm_prod]

/-- With prime-power pivot factors, the matrix price is the sum of the
actual pivot exponents times the local logarithmic unit. The original
family can be dependent and the pivot set can be empty. -/
theorem integral_span_clearing_matrix_pow_price {O V I F : Type*} [CommRing O]
    [AddCommGroup V] [Module O V] [Fintype I] [DecidableEq I] [NormedField F]
    (sigma : O →+* F) (pi : O) (ell : ℝ)
    (hpi : ‖sigma pi‖ = Real.exp (-ell))
    (y : I → V) (N : Submodule O V) (t : Finset I) (e : t → ℕ)
    (hspan : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hclear : ∀ j : t, pi ^ e j • y j ∈ N) :
    ∃ A : Matrix I I O, A.det = pi ^ (∑ j, e j) ∧
      ‖sigma A.det‖ = Real.exp (-(((∑ j, e j : ℕ) : ℝ) * ell)) ∧
      ∀ i, ∑ j, A i j • y j ∈ N := by
  obtain ⟨A, hdet, hrows⟩ :=
    integral_span_clearing_matrix y N t (fun j => pi ^ e j) hspan hclear
  have hd : A.det = pi ^ (∑ j, e j) := by
    simpa only [Finset.prod_pow_eq_pow_sum] using hdet
  refine ⟨A, hd, ?_, hrows⟩
  rw [hd]
  exact norm_map_pow_eq_exp_price sigma pi ell hpi _

/-- First remove redundancies modulo the integral target, then price the
actual pivot exponents. This is a local conditional construction; it makes
no uniform arithmetic assertion about how large those exponents are. -/
theorem exists_quotient_pivot_matrix_pow_price {K V Gamma I F : Type*} [Field K]
    [AddCommGroup V] [Module K V] [LinearOrder Gamma] [Fintype I] [DecidableEq I]
    [NormedField F] (O : Subring K) (v : K → Gamma)
    (nonzero : ∀ a ≠ 0, v 0 < v a)
    (integral : ∀ a b, b ≠ 0 → v a ≤ v b → a / b ∈ O)
    (sigma : O →+* F) (pi : O) (ell : ℝ)
    (hpi : ‖sigma pi‖ = Real.exp (-ell)) (y : I → V) (N : Submodule O V) :
    ∃ t : Finset I, (∀ i ∈ t, y i ∉ N) ∧ LinearIndependent K (fun i : t => y i) ∧
      (∀ i ∈ t, y i ∉ span O (y '' ((t.erase i : Finset I) : Set I)) ⊔ N) ∧
      ∀ e : t → ℕ, (∀ i : t, pi ^ e i • y i ∈ N) → ∃ A : Matrix I I O,
        A.det = pi ^ (∑ j, e j) ∧
        ‖sigma A.det‖ = Real.exp (-(((∑ j, e j : ℕ) : ℝ) * ell)) ∧
        ∀ i, ∑ j, A i j • y j ∈ N := by
  obtain ⟨t, hnon, hind, hmin, matrix⟩ :=
    exists_quotient_pivot_matrix O v nonzero integral y N
  refine ⟨t, hnon, hind, hmin, fun e he => ?_⟩
  obtain ⟨A, hdet, hrows⟩ := matrix (fun j => pi ^ e j) he
  have hd : A.det = pi ^ (∑ j, e j) := by
    simpa only [Finset.prod_pow_eq_pow_sum] using hdet
  refine ⟨A, hd, ?_, hrows⟩
  rw [hd]
  exact norm_map_pow_eq_exp_price sigma pi ell hpi _

/-- Preserve a measured logarithmic determinant price of an arbitrary
pivot-clearing matrix. This permits actual elementary-divisor improvements
inside the pivot block instead of charging each row separately. -/
theorem integral_span_recombination_matrix_price {O V I F : Type*} [CommRing O]
    [AddCommGroup V] [Module O V] [Fintype I] [DecidableEq I] [NormedField F]
    (sigma : O →+* F) (y : I → V) (N : Submodule O V) (t : Finset I)
    (B : Matrix t t O) (price : ℝ)
    (hspan : ∀ i, y i ∈ span O (Set.range fun j : t => y j) ⊔ N)
    (hclear : ∀ i : t, ∑ j : t, B i j • y j ∈ N)
    (hprice : Real.exp (-price) ≤ ‖sigma B.det‖) :
    ∃ A : Matrix I I O, A.det = B.det ∧
      Real.exp (-price) ≤ ‖sigma A.det‖ ∧
      ∀ i, ∑ j, A i j • y j ∈ N := by
  obtain ⟨A, hdet, hrows⟩ := integral_span_recombination_matrix y N t B hspan hclear
  exact ⟨A, hdet, by simpa only [hdet] using hprice, hrows⟩

end Zeta23.Step4Compression.Common
