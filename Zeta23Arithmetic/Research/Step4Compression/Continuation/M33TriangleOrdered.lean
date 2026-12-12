/-
Copyright 2026 Anthropic, PBC. Apache License, Version 2.0.
Adapted from Alpöge / Claude / Anthropic, lsernau/grh-lean,
commit 72fead102f663d5c7a407964a13dc0cf9d977207.
M33 changes the existential determinant witness into a literal ordered
operator product, retaining the square-law induction and attribution.
This is a source refactor/strengthening candidate, not an independent proof
of the retained triangle theorem. Uncompiled.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33TriangleOrderedDefs

noncomputable section
open ComplexInnerProductSpace Finset Module ComplexConjugate
open scoped InnerProductSpace

open Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {I V : Type} {F : ℕ → ℕ → Type} [∀ i n, NormedAddCommGroup (F i n)]
  [∀ i n, InnerProductSpace ℂ (F i n)] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {m : ℕ} {w : I → ℕ → ℕ} {M : ℕ → (I → ℂ) → Prop}
  {a : I → ∀ i n, F i n →ₗ[ℂ] F i (n+1)}
  {d : I → ∀ i n, F i (n+1) →ₗ[ℂ] F (i+1) n}
  {j : ∀ i, V →ₗᵢ[ℂ] F i 0} {G : Prop}
  (h : IsTriangle m w M a d j G) [∀ t n, NeZero (w t n)]
attribute [local simp] compUpTo inner_smul_right NeZero.ne
include h

/-- The first arrow has an actual Gram endomorphism on the entire base.
Use length_one, whose descent image lies in the next isometric base copy;
this avoids a new finite-dimensional adjoint existence dependency. -/
lemma IsTriangle.m33_first_gram_exists (i : ℕ) (hi : i < m) (t : I) :
    ∃ S : End ℂ V, ∀ x y : V,
      (w t 0 : ℂ) * ⟪a t i 0 (j i x),a t i 0 (j i y)⟫_ℂ = ⟪x,S y⟫_ℂ := by
  choose v hv _ using fun y : V => (h.length_one i hi t y).2
  let L : End ℂ V :=
    { toFun := v
      map_add' := by
        intro x y
        apply (j (i+1)).injective
        rw [map_add, hv (x+y), hv x, hv y]
        simp
      map_smul' := by
        intro c x
        apply (j (i+1)).injective
        rw [map_smul, hv (c • x), hv x]
        simp }
  refine ⟨(w t 0 : ℂ) • L, ?_⟩
  intro x y
  have hadj := (h.length_one i hi t x).1 (a t i 0 (j i y))
  have H : ⟪a t i 0 (j i x),a t i 0 (j i y)⟫_ℂ = ⟪x,L y⟫_ℂ := calc
    _ = conj (⟪a t i 0 (j i y),a t i 0 (j i x)⟫_ℂ) := (inner_conj_symm _ _).symm
    _ = conj (⟪d t i 0 (a t i 0 (j i y)),j (i+1) x⟫_ℂ) := by rw [hadj]
    _ = ⟪j (i+1) x,d t i 0 (a t i 0 (j i y))⟫_ℂ := inner_conj_symm _ _
    _ = ⟪j (i+1) x,j (i+1) (L y)⟫_ℂ := by rw [show j (i+1) (L y) = _ from hv y]
    _ = _ := (j (i+1)).inner_map_map _ _
  simpa only [LinearMap.smul_apply,inner_smul_right] using congrArg (fun z : ℂ => (w t 0 : ℂ)*z) H

/-- Stronger source statement: retain the exact product, not merely det T.
The proof follows the original TriangleNorms induction with the tail
witness substituted by its recursive value. -/
lemma IsTriangle.m33_inner_weightedChain_ordered (hG : G) {U : Type}
    [AddCommGroup U] [Module ℂ U] {s : U → V} (S : I → ℕ → End ℂ U)
    (hS : ∀ i < m, ∀ t x y,
      (w t 0 : ℂ) * ⟪a t i 0 (j i x),a t i 0 (j i (s y))⟫_ℂ = ⟪x,s (S t i y)⟫_ℂ) :
    ∀ n i, i+n=m → ∃ κ, M (n*n) κ ∧ ∀ t x y,
      ⟪weightedChain w a t i n (j i x),weightedChain w a t i n (j i (s y))⟫_ℂ =
        κ t * (w t 0 * (w t 1 : ℂ)^n / w t n) *
          ⟪x,s (m33OrderedGram (S t) n i y)⟫_ℂ := by
  intro n
  induction n with
  | zero =>
    intro i hi
    refine ⟨1,h.1,?_⟩
    intro t x y
    simp [m33OrderedGram,field]
  | succ n ih =>
    intro i hi
    obtain ⟨κtail,k,E⟩ := ih i.succ (by omega)
    obtain ⟨β,κ,e,l⟩ := h.weightedChain_descent i n (by omega)
    have hstep := (l hG).2
    choose g z q p using h.4 i (by omega)
    refine ⟨κ * β * κtail, h.2 (l hG).1 k ?_, ?_⟩
    · simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    · intro t x y
      have hdesc := e t (j i x)
      rw [← q t x] at hdesc
      by_cases hβ : β t = 0
      · simp [hβ] at hdesc
        have hx := p t x (h.eq_zero_of_weightedChain (t := t) n (i + 1) (by omega) _ hdesc)
        simp [hx]
      · let v := m33OrderedGram (S t) n (i + 1) y
        let A := weightedChain w a t i (n + 1) (j i x)
        let B := weightedChain w a t (i + 1) n (j (i + 1) (s y))
        have hw0 : (w t 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
        have hw1 : (w t 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
        have hwn : (w t n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
        have hws : (w t (n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
        have hfirst : (w t 0 : ℂ) * ⟪z t x, s v⟫_ℂ = ⟪x, s (S t i v)⟫_ℂ := by
          have hbase : ⟪z t x, s v⟫_ℂ = ⟪a t i 0 (j i x), a t i 0 (j i (s v))⟫_ℂ := calc
            _ = ⟪j (i + 1) (z t x), j (i + 1) (s v)⟫_ℂ := ((j (i + 1)).inner_map_map _ _).symm
            _ = ⟪d t i 0 (a t i 0 (j i x)), j (i + 1) (s v)⟫_ℂ := by rw [q t x]
            _ = _ := (g t (s v) (a t i 0 (j i x))).symm
          rw [hbase]
          exact hS i (by omega) t x v
        have hfactor :
            (w t (n + 1) / w t 1 / w t 0 / β t : ℂ) * ⟪d t i n A, B⟫_ℂ =
            ⟪weightedChain w a t (i + 1) n (j (i + 1) (z t x)), B⟫_ℂ := by
          rw [hdesc, inner_smul_left]
          simp only [← Complex.star_def, star_div₀, star_natCast, star_star] <;> rfl
        have hscaled :
            ⟪d t i n A, B⟫_ℂ =
            (w t 1 * w t 0 * β t / w t (n + 1) : ℂ) *
              (κtail t * (w t 0 * (w t 1 : ℂ)^n / w t n) * ⟪z t x, s v⟫_ℂ) := by
          calc
            _ = (w t 1 * w t 0 * β t / w t (n + 1) : ℂ) *
                ((w t (n + 1) / w t 1 / w t 0 / β t : ℂ) * ⟪d t i n A, B⟫_ℂ) := by
              field_simp [hw0, hw1, hws, hβ] <;> ring
            _ = _ := by rw [hfactor, E t (z t x) y]
        have hchain :
            ⟪A, weightedChain w a t i (n + 1) (j i (s y))⟫_ℂ =
            (w t n : ℂ) * κ t * ⟪d t i n A, B⟫_ℂ := by
          rw [show weightedChain w a t i (n + 1) (j i (s y)) =
            (w t n : ℂ) • a t i n (weightedChain w a t i n (j i (s y))) from rfl,
            inner_smul_right, hstep t (s y) A, mul_assoc]
        change ⟪A, weightedChain w a t i (n + 1) (j i (s y))⟫_ℂ =
          κ t * β t * κtail t * (w t 0 * (w t 1 : ℂ)^(n + 1) / w t (n + 1)) *
            ⟪x, s (S t i v)⟫_ℂ
        rw [hchain, hscaled, ← hfirst, pow_succ]
        field_simp [hwn, hws] <;> ring

/-- Pick first-arrow Gram operators for all offsets and twist indices;
unused offsets have a zero map, not an asserted Gram identity. -/
lemma IsTriangle.m33_first_gram_family : ∃ S : I → ℕ → End ℂ V,
    ∀ i < m, ∀ t x y,
      (w t 0 : ℂ)*⟪a t i 0 (j i x),a t i 0 (j i y)⟫_ℂ = ⟪x,S t i y⟫_ℂ := by
  classical
  have H (t : I) (i : ℕ) : ∃ S : End ℂ V, i < m → ∀ x y,
      (w t 0 : ℂ)*⟪a t i 0 (j i x),a t i 0 (j i y)⟫_ℂ = ⟪x,S y⟫_ℂ := by
    by_cases hi : i < m
    · obtain ⟨S,hS⟩ := h.m33_first_gram_exists i hi t
      exact ⟨S,fun _ => hS⟩
    · exact ⟨0,fun hbad => False.elim (hi hbad)⟩
  choose S hS using H
  exact ⟨S,fun i hi t => hS t i hi⟩
