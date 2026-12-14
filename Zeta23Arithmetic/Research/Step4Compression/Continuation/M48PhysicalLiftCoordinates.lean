import Mathlib.LinearAlgebra.Quotient.Basic
import Zeta23Arithmetic.New.Core.ModuleIndex
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M47PhysicalOrbitDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CoordinateDefs

/-!
R3-02 follow-up: authenticate the actual physical lift and its coordinates.
The theta chain, principal-level forms, projected Poincare construction and
integral-form target retain Alpöge / Claude / Anthropic attribution,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.

These are candidate proof bodies, without a compilation or qualification
receipt. The independent literal expectations were frozen before this file.
The physical lift is injective; the projected Poincare map need not be.
Coordinates transport the actual local integral target. They introduce no
new determinant charge and do not identify that target with the standard
coordinate lattice. The R3-01 rank lower bound and positivity are explicit
inputs to the final adapter, not asserted established here.
-/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped BigOperators Classical Pointwise

private lemma physical_ker_comp_of_injective
    {U V W : Type*} [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    (T : V →ₗ[ℂ] W) (hT : Function.Injective T) (f : U →ₗ[ℂ] V) :
    (T.comp f).ker = f.ker := by
  ext x
  change T (f x) = 0 ↔ f x = 0
  constructor
  · intro h
    exact hT (h.trans T.map_zero.symm)
  · intro h
    rw [h, map_zero]

private lemma physical_finrank_range_comp_of_injective
    {U V W : Type*} [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    (T : V →ₗ[ℂ] W) (hT : Function.Injective T) (f : U →ₗ[ℂ] V) :
    finrank ℂ (T.comp f).range = finrank ℂ f.range := by
  let g := T.comp f.range.subtype
  have hg : Function.Injective g := hT.comp f.range.subtype_injective
  have hr : g.range = (T.comp f).range := by
    simp [g, LinearMap.range_comp]
  exact (congrArg (fun S : Submodule ℂ W => finrank ℂ ↥S) hr).symm.trans
    (LinearEquiv.ofInjective g hg).finrank_eq.symm

namespace Data

/-- The literal finite sum of projected maps has the same kernel and rank
after the actual theta lift. The range-restricted physical carrier includes
back into the actual level-form space by precisely the same theta map. -/
theorem m48_actual_lift_family {P : Parameters} (D : Data P) (q : ℚ)
    {n : ℕ} (s : Fin n → D.G) :
    let F : (Fin n → D.ramifiedColumns) →ₗ[ℂ] D.rows :=
      ∑ i, (((q : ℂ) • D.projectedPoincare (s i)).comp (LinearMap.proj i))
    (∀ ϑ : D.MFoldTwist, Function.Injective (D.Θ ϑ)) ∧
      Function.Injective D.m47LiftMap ∧
      D.m47LiftedRows.subtype.comp (D.m47LiftMap.comp F) = (D.Θ 1).comp F ∧
      (D.m47LiftMap.comp F).ker = F.ker ∧
      (∀ ϑ : D.MFoldTwist,
        ((D.Θ ϑ).comp F).ker = F.ker ∧
        finrank ℂ ((D.Θ ϑ).comp F).range = finrank ℂ F.range) := by
  intro F
  have htheta (ϑ : D.MFoldTwist) : Function.Injective (D.Θ ϑ) :=
    (D.iotaAtLevel_injective ϑ).comp D.rows.subtype_injective
  have hlift : Function.Injective D.m47LiftMap := by
    intro x y h
    exact htheta 1 (congrArg Subtype.val h)
  refine ⟨htheta, hlift, rfl,
    physical_ker_comp_of_injective D.m47LiftMap hlift F, ?_⟩
  intro ϑ
  exact ⟨physical_ker_comp_of_injective (D.Θ ϑ) (htheta ϑ) F,
    physical_finrank_range_comp_of_injective (D.Θ ϑ) (htheta ϑ) F⟩

/-- Actual orthonormal coordinates carry the actual local integral target
and every clearing matrix exactly. The target uses the inverse coordinate
map followed by the required twist, including when that twist is not 1. -/
theorem m48_actual_coordinate_target {P : Parameters} (D : Data P)
    {p : ℕ} [Fact p.Prime] (ι : PadicPlace p) (ϑ : D.MFoldTwist)
    (b : OrthonormalBasis (Fin D.rowDim) ℂ D.m47LiftedRows)
    (q : ℚ) {n : ℕ} (s : Fin n → D.G) :
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    let F : (Fin n → D.ramifiedColumns) →ₗ[ℂ] D.rows :=
      ∑ i, (((q : ℂ) • D.projectedPoincare (s i)).comp (LinearMap.proj i))
    let e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ) :=
      D.m47LiftEquiv.trans (m43Coord b)
    let C : (Fin n → D.ramifiedColumns) →ₗ[ℂ] (Fin D.rowDim → ℂ) :=
      e.toLinearMap.comp F
    let N : Submodule embValRing D.rows :=
      (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    let Nc : Submodule embValRing (Fin D.rowDim → ℂ) :=
      (integralForms ι).comap
        (((D.Θ ϑ).comp e.symm.toLinearMap).restrictScalars embValRing)
    Nc = N.map (e.toLinearMap.restrictScalars embValRing) ∧
      Nc.comap (C.restrictScalars embValRing) =
        N.comap (F.restrictScalars embValRing) ∧
      (∃ E : (D.rows ⧸ N) ≃ₗ[embValRing] ((Fin D.rowDim → ℂ) ⧸ Nc),
        ∀ x : D.rows, E (N.mkQ x) = Nc.mkQ (e x)) ∧
      (∀ (A : Submodule embValRing (Fin n → D.ramifiedColumns)) (z : embValRing),
        IndexDvd (A.map (F.restrictScalars embValRing)) N z ↔
          IndexDvd (A.map (C.restrictScalars embValRing)) Nc z) ∧
      (∀ (m : ℕ) (x : Fin m → (Fin n → D.ramifiedColumns))
        (U : Matrix (Fin m) (Fin m) embValRing),
        (∀ i, D.Θ ϑ (∑ k, U i k • F (x k)) ∈ integralForms ι) ↔
          ∀ i, ∑ k, U i k • C (x k) ∈ Nc) := by
  letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
  dsimp only
  let F : (Fin n → D.ramifiedColumns) →ₗ[ℂ] D.rows :=
    ∑ i, (((q : ℂ) • D.projectedPoincare (s i)).comp (LinearMap.proj i))
  let e : D.rows ≃ₗ[ℂ] (Fin D.rowDim → ℂ) :=
    D.m47LiftEquiv.trans (m43Coord b)
  let C : (Fin n → D.ramifiedColumns) →ₗ[ℂ] (Fin D.rowDim → ℂ) :=
    e.toLinearMap.comp F
  let N : Submodule embValRing D.rows :=
    (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
  let Nc : Submodule embValRing (Fin D.rowDim → ℂ) :=
    (integralForms ι).comap
      (((D.Θ ϑ).comp e.symm.toLinearMap).restrictScalars embValRing)
  let eO := e.toLinearMap.restrictScalars embValRing
  let eOinv := e.symm.toLinearMap.restrictScalars embValRing
  have heN (x : D.rows) : e x ∈ Nc ↔ x ∈ N := by
    change D.Θ ϑ (e.symm (e x)) ∈ integralForms ι ↔
      D.Θ ϑ x ∈ integralForms ι
    rw [e.symm_apply_apply]
  have hforward : N ≤ Nc.comap eO := by
    intro x hx
    exact (heN x).2 hx
  have hback : Nc ≤ N.comap eOinv := by
    intro y hy
    exact hy
  have htarget : Nc = N.map eO := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, hback hy, ?_⟩
      exact e.apply_symm_apply y
    · rintro ⟨x, hx, rfl⟩
      exact (heN x).2 hx
  refine ⟨htarget, ?_, ?_, ?_, ?_⟩
  · ext x
    change e (F x) ∈ Nc ↔ F x ∈ N
    exact heN (F x)
  · let g := N.mapQ Nc eO hforward
    let h := Nc.mapQ N eOinv hback
    have hleft : Function.LeftInverse h g := by
      intro z
      obtain ⟨x, rfl⟩ := N.mkQ_surjective z
      change N.mkQ (e.symm (e x)) = N.mkQ x
      rw [e.symm_apply_apply]
    have hright : Function.RightInverse h g := by
      intro z
      obtain ⟨y, rfl⟩ := Nc.mkQ_surjective z
      change Nc.mkQ (e (e.symm y)) = Nc.mkQ y
      rw [e.apply_symm_apply]
    exact ⟨LinearEquiv.ofBijective g ⟨hleft.injective, hright.surjective⟩,
      fun _ => rfl⟩
  · intro A z
    constructor
    · intro h
      refine h.map eO ?_ ?_
      · rintro y ⟨x, hx, rfl⟩
        apply (show (A.map (F.restrictScalars embValRing)).map eO ≤
          (A.map (F.restrictScalars embValRing)).map eO ⊔ Nc from le_sup_left)
        exact ⟨F x, ⟨x, hx, rfl⟩, rfl⟩
      · exact htarget.ge
    · intro h
      refine h.comap eO ?_ ?_
      · rintro y ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · intro x _ hx
        exact (heN x).1 hx
  · intro m x U
    have hsum (i : Fin m) : (∑ k, U i k • C (x k)) =
        e (∑ k, U i k • F (x k)) := by
      change _ = eO (∑ k, U i k • F (x k))
      simp only [map_sum, map_smul]
      rfl
    constructor
    · intro h i
      rw [hsum]
      exact (heN _).2 (h i)
    · intro h i
      have hi := h i
      rw [hsum] at hi
      exact (heN _).1 hi

/-- Transport the literal proposed R3-01 rank inputs through the nonzero
chosen rational scale, the authenticated theta range and actual orthonormal
coordinates. The indexed entry is nonzero over C; no local denominator or
integrality estimate for that entry is claimed. -/
theorem m48_actual_coordinate_rank {P : Parameters} (D : Data P)
    (b : OrthonormalBasis (Fin D.rowDim) ℂ D.m47LiftedRows)
    (a : Basis (Fin (finrank ℂ D.ramifiedColumns)) ℂ D.ramifiedColumns)
    (q : ℚ) (hq : q ≠ 0) (s : D.G)
    (hRank : (1 - 5001 / (1000 * D.b ^ 4)) * (finrank ℂ D.Column : ℝ) ≤
      (finrank ℂ (D.projectedPoincare s).range : ℝ))
    (hPos : 0 < finrank ℂ (D.projectedPoincare s).range) :
    let C : D.ramifiedColumns →ₗ[ℂ] (Fin D.rowDim → ℂ) :=
      (D.m47LiftEquiv.trans (m43Coord b)).toLinearMap.comp
        ((q : ℂ) • D.projectedPoincare s)
    finrank ℂ C.range = finrank ℂ (D.projectedPoincare s).range ∧
      (1 - 5001 / (1000 * D.b ^ 4)) * (finrank ℂ D.Column : ℝ) ≤
        (finrank ℂ C.range : ℝ) ∧
      ∃ (j : Fin (finrank ℂ D.ramifiedColumns)) (i : Fin D.rowDim), C (a j) i ≠ 0 := by
  intro C
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hrange : (((q : ℂ) • D.projectedPoincare s).range) =
      (D.projectedPoincare s).range := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨(q : ℂ) • x, ?_⟩
      change (q : ℂ) • D.projectedPoincare s x = y at hx
      exact ((D.projectedPoincare s).map_smul (q : ℂ) x).trans hx
    · rintro ⟨x, hx⟩
      refine ⟨(q : ℂ)⁻¹ • x, ?_⟩
      change (q : ℂ) • D.projectedPoincare s ((q : ℂ)⁻¹ • x) = y
      rw [map_smul, smul_smul, mul_inv_cancel₀ hqC, one_smul]
      exact hx
  have hdim : finrank ℂ C.range = finrank ℂ (D.projectedPoincare s).range := by
    have h := physical_finrank_range_comp_of_injective
      (D.m47LiftEquiv.trans (m43Coord b)).toLinearMap
      (D.m47LiftEquiv.trans (m43Coord b)).injective
      ((q : ℂ) • D.projectedPoincare s)
    simpa only [hrange] using h
  refine ⟨hdim, ?_, ?_⟩
  · rw [hdim]
    exact hRank
  · by_contra hentry
    push_neg at hentry
    have hzero : C = 0 := by
      apply a.ext
      intro j
      ext i
      exact hentry j i
    have hpos : 0 < finrank ℂ C.range := by
      rw [hdim]
      exact hPos
    simpa [hzero] using hpos

end Data
