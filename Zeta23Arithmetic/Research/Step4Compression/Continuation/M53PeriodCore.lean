import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M53: generic coefficient normalization and fixed-prefix algebra.
Source candidates only. No automorphic arithmetic is imported. -/
noncomputable section
open Matrix Submodule
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- A scaled left inverse of the actual dual-pairing matrix makes the
bilinear tests separating, without assuming the matrix is unimodular. -/
theorem m53_dual_test_separates {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix J I ℂ) (C : Matrix I J ℂ) (h : ℂ) (hh : h ≠ 0)
    (hleft : ∀ w : I → ℂ, C *ᵥ (A *ᵥ w) = h • w)
    (w : I → ℂ) (htest : ∀ v : J → ℂ, v ⬝ᵥ (A *ᵥ w) = 0) : w = 0 := by
  classical
  have hw : A *ᵥ w = 0 := by
    funext j
    simpa using htest (Pi.single j 1)
  have he := hleft w
  rw [hw, Matrix.mulVec_zero] at he
  funext i
  have hz : h*w i=0 := by simpa using (congrFun he i).symm
  exact (mul_eq_zero.mp hz).resolve_left hh

/-- The factor nu multiplies the raw period in the coefficient identity.
The reciprocal factor in the common normalization is essential. -/
theorem m53_normalized_coefficient (a p c c0 β ν h N : ℂ)
    (hc : c ≠ 0) (hc0 : c0 ≠ 0) (hβ : β ≠ 0) (hν : ν ≠ 0)
    (he : a = ν * (β / c) * p) :
    (c/c0) * (h*N*c0/(β*ν)) * a = h*N*p := by
  rw [he]
  field_simp [hc,hc0,hβ,hν]

/-- Nonzero scaling on the complement does not change independence of the
same prefix and complement. In particular it need not scale the prefix. -/
theorem m53_scale_append {W : Type*} [AddCommGroup W] [Module ℂ W]
    {n k : ℕ} (y : Fin n → W) (z : Fin k → W) (scale : ℂ) (hscale : scale ≠ 0)
    (hi : LinearIndependent ℂ (Sum.elim y z)) :
    LinearIndependent ℂ (Sum.elim y (fun i => scale • z i)) := by
  let u : Fin n ⊕ Fin k → ℂˣ := Sum.elim (fun _ => 1) (fun _ => Units.mk0 scale hscale)
  have hu := hi.units_smul u
  convert hu using 1
  funext i
  cases i <;> simp [u,Pi.smul_apply]

/-- Projection and the raw source map carry a spanning set to a spanning
set if their composite is onto; no normalized generator theorem is needed. -/
theorem m53_span_image_top {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (F : U →ₗ[ℂ] W) (S : Set U)
    (hS : span ℂ S = ⊤) (hF : F.range = ⊤) : span ℂ (F '' S) = ⊤ := by
  rw [← Submodule.map_span, hS, ← LinearMap.range_eq_map, hF]

/-- Empty quotient: no auxiliary basis vector or normalization is needed. -/
theorem m53_empty_append {W : Type*} [AddCommGroup W] [Module ℂ W]
    {n : ℕ} (y : Fin n → W) (z : Fin 0 → W) (hi : LinearIndependent ℂ y) :
    LinearIndependent ℂ (Sum.elim y z) := by
  let f : Fin n ⊕ Fin 0 → Fin n := Sum.elim id Fin.elim0
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl hab
      | inr b => exact Fin.elim0 b
    | inr a => exact Fin.elim0 a
  convert hi.comp f hf using 1
  funext a
  cases a with
  | inl a => rfl
  | inr a => exact Fin.elim0 a

/-- Integer rank gap forces the empty quotient when the quartic allowance
is strictly below one. This is a sufficient criterion, not a claim that
all actual data satisfy it. -/
theorem m53_empty_of_quartic (b d : ℝ) (k : ℕ)
    (hb : 0 ≤ b) (hgap : 104*d < b^4) (hk : (k:ℝ)*b^4 ≤ 104*d) : k = 0 := by
  by_contra hn
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h := mul_le_mul_of_nonneg_right hk1 (pow_nonneg hb 4)
  linarith only [h,hgap,hk]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
