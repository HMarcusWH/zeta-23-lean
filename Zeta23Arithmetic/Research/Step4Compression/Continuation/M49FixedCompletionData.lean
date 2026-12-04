import Zeta23Arithmetic.Research.Step4Compression.S34.DefectCompletion

/-!
M49 fixed-prefix completion candidate. Uncompiled. The period-generator
span is an explicit input. The source basis extension and integral local
block construction adapt M22/M25/M17 and Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
No claim of independent proof of retained period or height arithmetic.
-/

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters Data Space LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

abbrev m49Beta {P : Parameters} (D : Data P) : ℝ := D.x^99+D.x₁^2*D.b^2
abbrev m49G {P : Parameters} (D : Data P) : ℝ :=
  ((2*D.m*D.m : ℕ):ℝ)*(2*(D.t:ℝ)*D.x^999)
abbrev m49Q {P : Parameters} (D : Data P) (k : ℕ) : ℝ := (k:ℝ)*m49Beta D

abbrev m49Gamma {P : Parameters} (D : Data P) (c : D.MFoldTwist → ℂˣ)
    (θ : PrimePadicIso → D.MFoldTwist) (ι : PrimePadicIso) : ℂ :=
  (c (θ ι)/c 1:ℂ)

abbrev m49Lattice {P : Parameters} (D : Data P) (θ : PrimePadicIso → D.MFoldTwist)
    (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]) :
    Set (LevelPlaces.LevelForm _ _ (D.lastLevelChar (θ ι)) D.columnsY (D.lastEntry D.m)) :=
  (integralForms ⟨j⟩).carrier

/-- The actual completion before existential erasure. In particular the
period scale and each pre-projection generator remain visible. A single
index-loss sequence is chosen from the literal prefix's IndexLe receipt. -/
structure M49FixedCompletion {P : Parameters} (D : Data P)
    (n : ℕ) (y : Fin n → D.rows) (V δ : ℝ) where
  k : ℕ
  z : Fin k → D.rows
  period : D.MFoldTwist → ℂˣ
  period_cost : D.CostsSquares (2*D.m*D.m) (period ·)
  generator : Fin k → D.principalForms (D.spaceY 0)
  generator_eq : ∀ a, D.goodProjTranslate 1 (generator a) = z a
  generator_integral : ∀ (a : Fin k) ϑ l [Fact l.Prime] ι,
    l.Coprime ϑ.levelNorm →
      (period ϑ/period 1:ℂ) • D.iotaAtLevel ϑ (generator a) ∈ integralForms (l:=l) ι
  generator_norm : ∀ (a : Fin k) (σ : ℂ ≃+* ℂ) g,
    weylNormSq (σ ∘ (D.ι .one (generator a)).1 g) ≤ exp (D.x₁^2*D.b^2)
  θ : PrimePadicIso → D.MFoldTwist
  fit : D.IsFitFamily θ
  e : ℕ → ℝ
  sum_e : ∀ U : Finset ℕ, ∑ l ∈ U, e l ≤ δ
  prefix_index : ∀ l [Fact l.Prime] (ι : PadicPlace l) ϑ,
    l.Coprime ϑ.levelNorm → ∃ U : Matrix (Fin n) (Fin n) embValRing,
      exp (-e l) ≤ ‖ιₚ U.det‖ ∧ ∀ i, D.Θ ϑ (∑ a, U i a • y a) ∈ integralForms ι
  independent : LinearIndependent ℂ (y ⊕ᵥ z)
  dim_eq : D.rowDim = n+k
  prefix_cov : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V

end Zeta23Arithmetic.Research.Step4Compression.Continuation
