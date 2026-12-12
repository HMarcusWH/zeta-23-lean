/-
Copyright 2026 Anthropic, PBC. Apache License, Version 2.0.
Adapted from the Alpöge / Claude / Anthropic proof, lsernau/grh-lean,
commit 72fead102f663d5c7a407964a13dc0cf9d977207.
The original license and notices are in Zeta23Arithmetic/New.
-/
import Zeta23Arithmetic.New.Rows.ComparisonForms

/-! The comparison-form construction uses positive row dimension to show
that every kernel scalar is nonzero. Supply the dimension proof explicitly. -/

noncomputable section
open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair
seal Subgroup.one levelSpace weylGauge
attribute [local simp] apply_eq_evalForm map_classSum levelOf_le_Kf classSum

theorem s3_exists_comparison_forms_of_row_pos {P : Parameters} {D : Data P}
    (j : D.LiftIndex) (hrow : 0 < D.rowDim) :
    ∃ (γ : D.Twist → ℂ) (A : Tables j →ₗ[ℂ] D.goodForms (D.spaceW j))
      (gl : ∀ ϑ : D.Twist, Tables j →ₗ[ℂ] (D.auxPair ϑ j).FormV), (∀ ϑ, γ ϑ ≠ 0 ∧ ‖γ ϑ / γ 1‖ ^ 2 = Data.heckeValueProd j ϑ / Data.heckeValueProd j 1) ∧
  (∀ ϑ : D.Twist,
    (LinearMap.adjoint (𝕜 := ℂ) (E := D.goodForms (D.spaceW j)) (F := (D.auxPair ϑ j).FormV)
      (D.goodLift ϑ j) ∘ₗ gl ϑ : Tables j →ₗ[ℂ] D.goodForms (D.spaceW j)) = γ ϑ • A) ∧
  Function.Surjective A ∧ (∀ (ϑ :
  D.Twist) y, AuxPair.IsTested _ D.e₀ (D.goodLift ϑ j).rangeᗮ (gl ϑ ((LinearMap.adjoint (𝕜 := ℂ) (F := D.goodForms (D.spaceW j)) A) y))) ∧
  (∀ ϑ ζ l [Fact l.Prime] (φ : PadicPlace l), l.Coprime ϑ.levelNorm → (∀ a, weylGauge (ι :=
  ⟨φ.ιₚ.comp conj⟩) _ 0 a.2.out (star (ζ a)) ≤ 1) → gl ϑ ζ ∈ LevelForm.integralForms φ) ∧ ∀ ζ σ,
  smallHookNumber j * (gl 1 ζ).normSqAt σ ≤ exp (2 * (D.r * D.B₀)) * ∑ a, weylNormSq (σ ∘ ζ a) := by
  choose _ κ hn e using cosetKernelSum_eq_fNatural (a := D.CarrierIndex ⊕ BigIndex j) j
  replace e ϑ i g := e ϑ (.fromCols 1 0) i g ((splittingV j ϑ).stackOverGenScalar i.1)
    (by erw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul]; simp)
  have hκ ϑ : κ ϑ ≠ 0 := fun h ↦
    hrow.ne' ((D.finrank_rows_eq_finrank_goodForms j).trans
    (finrank_zero_iff_forall_zero.2 (eq_zero_of_integral_fNatural_tableTheta · (by simp [e ϑ, h]))))
  have U ϑ := inner_adjoint_comparisonForm j ϑ (e ϑ)
  let A : Tables j →ₗ[ℂ] D.goodForms (D.spaceW j) :=
    LinearMap.adjoint (𝕜 := ℂ) (E := D.goodForms (D.spaceW j))
      (F := (D.auxPair (1 : D.Twist) j).FormV) (D.goodLift (1 : D.Twist) j) ∘ₗ comparisonForm j 1
  have hOrthogonal : A.rangeᗮ = (⊥ : Submodule ℂ (D.goodForms (D.spaceW j))) := by
    apply bot_unique
    intro F m
    apply Submodule.mem_bot.mpr
    refine eq_zero_of_integral_fNatural_tableTheta F fun i ζ ↦ ?_
    have := (U ..).symm.trans (mul_eq_zero_of_right _
      (inner_eq_zero_symm.1 (m _ ⟨.toLp 2 fun b ↦ ite (b.1 = i) ζ 0 b.2, rfl⟩)))
    rw [Fintype.sum_eq_single i (by simp +contextual [tableTheta, ← modKernelBilin_apply])] at this
    simpa [(lineScale j).2.1, DividedLattice.weilScalar, NeZero.ne]
  have hRange : A.range = ⊤ := orthogonal_eq_bot_iff.mp hOrthogonal
  have hSurj : Function.Surjective A := range_eq_top.mp hRange
  refine ⟨(conj <| κ 1 / κ ·), A, comparisonForm j, fun ϑ ↦ ?_, fun ϑ ↦ ?_, hSurj,
    fun ϑ F _ _ _ Ξ m ↦ ?_, comparisonForm_mem_integralForms j, normSqAt_comparisonForm_le j⟩
  · simp; clear * - hn hκ
    grind [Complex.ofReal_eq_zero, norm_eq_zero]
  · exact LinearMap.ext fun ζ ↦ ext_inner_left ℂ fun F ↦ by
      simpa [A, inner_smul_right, hκ, field, mul_comm] using (U ϑ ..).trans (U 1 ..).symm
  · rw [← adjoint_inner_left, adjoint_inner_right, inner_eq_zero_symm]
    simpa [A, hκ, tableTheta_adjoint_eq_zero _ _ m] using U 1 F ((comparisonForm j ϑ).adjoint Ξ)

end
