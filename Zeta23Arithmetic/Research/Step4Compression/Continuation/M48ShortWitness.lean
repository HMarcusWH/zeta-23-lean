import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48TaggedBasis
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ShortWitnessData
import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! M48: the actual scale, generators, tags, selected span, index and
covolume are retained in a single witness. The normalization is an
explicit premise here. Source arithmetic credited to Alpöge / Claude /
Anthropic, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache-2.0. All candidate bodies are uncompiled. -/
noncomputable section
open Finset Module LinearMap Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.Common

variable {P : Parameters}

/-- Literal retained source interface, isolated from either proof value. -/
theorem m48_normalization_of_literal (D : Data P)
    (h : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧
      (∃ S ⊆ D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ,
        (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget)) ∧
      ∀ (t : Finset D.G) n (y : Fin n → _),
        (∀ i, y i ∈ Set.image2 (B ·) t D.integralRamified) →
        D.IndexLe y (t.card*finrank ℂ D.Column*D.budget)) :
    Nonempty (M48Normalization D) := by
  obtain ⟨q,hq,B,hB,⟨S,hS,hspan,hnorm⟩,hindex⟩ := h
  subst B
  exact ⟨{
    q := q
    q_pos := hq
    S := S
    integral := hS
    spanning := hspan
    norm_bound := hnorm
    index_bound := hindex }⟩

/-- The second rational scale is nonzero. The seesaw scalar in the
original projectedPoincare is kept exactly, not selected again. -/
theorem m48_scaled_range (D : Data P) (q : ℚ) (hq : 0 < q) (s : D.G) :
    (m48ScaledMap D q s).range = (D.projectedPoincare s).range := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  change ((q : ℂ) • D.projectedPoincare s).range = (D.projectedPoincare s).range
  exact LinearMap.range_smul _ _ hqC

/-- Exact selected short witness on an arbitrary t, including t=∅. -/
theorem m48_short_witness (D : Data P) (N : M48Normalization D) (t : Finset D.G) :
    Nonempty (M48ShortWitness D t) := by
  classical
  letI : AddCommGroup D.ramifiedColumns := m48RamifiedColumnsAddCommGroup D
  letI : Module.Finite ℂ D.Column := Module.Finite.equiv D.columnCoords.symm
  letI : Module.Finite ℂ D.ramifiedColumns := Module.Finite.range (D.ramifyingOp univ)
  obtain ⟨A⟩ := m48_tagged_basis_exists (m48ScaledMap D N.q) t N.S N.spanning
  have hR (s : D.G) := m48_scaled_range D N.q N.q_pos s
  have ho : span ℂ (Set.range A.y) = ⨆ s ∈ t, (D.projectedPoincare s).range := by
    rw [A.row_span_original]; simp_rw [hR]
  have hu : span ℂ (Set.range A.y) = ⨆ s ∈ A.used, (D.projectedPoincare s).range := by
    rw [A.row_span_used]; simp_rw [hR]
  -- Transport the already proved span equalities before applying finrank.
  -- Rewriting under the dependent subtype directly did not find the ranges.
  have hdo : A.n = finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) :=
    A.row_dim_original.trans
      (congrArg (fun K : Submodule ℂ D.rows => finrank ℂ ↥K)
        (A.row_span_original.symm.trans ho))
  have hdu : A.n = finrank ℂ ↥(⨆ s ∈ A.used, (D.projectedPoincare s).range) :=
    A.row_dim_used.trans
      (congrArg (fun K : Submodule ℂ D.rows => finrank ℂ ↥K)
        (A.row_span_used.symm.trans hu))
  have hm : ∀ i, A.y i ∈ Set.image2 (fun s φ => m48ScaledMap D N.q s φ)
      (A.used : Set D.G) D.integralRamified := by
    intro i
    exact ⟨(A.tag i).1,(A.used_iff _).mpr ⟨i,rfl⟩,A.a (A.tag i).2,
      N.integral (A.column_mem _),(A.row_eq i).symm⟩
  have hn : ∀ i (σ : ℂ ≃+* ℂ), (D.Θ 1 (A.y i)).normSqAt σ ≤
      exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget) := by
    intro i σ
    rw [A.row_eq i]
    exact N.norm_bound _ (A.column_mem _) _ σ
  have hc : ∀ σ, covolumeSq (D.Θ 1 ∘ A.y) σ ≤
      exp (A.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)) := by
    intro σ
    exact covolumeSq_le (fun i => hn i σ)
  exact ⟨{
    normalization := N
    basis := A
    original_span := ho
    used_span := hu
    original_dim := hdo
    used_dim := hdu
    member_integral_image := hm
    index := N.index_bound A.used A.n A.y hm
    norm_all := hn
    covolume := hc }⟩

/-- New actual budget bound, valid for all selected families, without
claiming that an index bound may be decreased by monotonicity. -/
theorem m48_pruned_budget (D : Data P) (t : Finset D.G) (w : M48ShortWitness D t) :
    (w.basis.used.card:ℝ)*finrank ℂ D.Column*D.budget ≤
      ((min t.card w.basis.n : ℕ) : ℝ)*finrank ℂ D.Column*D.budget := by
  have h : w.basis.used.card ≤ min t.card w.basis.n :=
    le_min w.basis.used_card_le_original w.basis.used_card_le_rows
  have h' : (w.basis.used.card:ℝ) ≤ ((min t.card w.basis.n : ℕ) : ℝ) := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h' (by positivity)) (Data.HasLogBound.pos D).le

/-- Consume the literal witness instead of selecting another family.
The original exact-short statement has no positive-n requirement. -/
theorem m48_exact_short_of_witness (D : Data P) (t : Finset D.G) (w : M48ShortWitness D t)
    (ht : (t.card:ℝ)*finrank ℂ D.Column ≤ 5*D.rowDim*log (1+D.b^2))
    (hr : (1-4/D.b^2)*D.rowDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)) :
    ExactShort D := by
  have ht' : (w.basis.used.card:ℝ) ≤ t.card := by exact_mod_cast w.basis.used_card_le_original
  have hcost := (mul_le_mul_of_nonneg_right ht' (by positivity : 0≤(finrank ℂ D.Column:ℝ))).trans ht
  rw [← w.original_dim] at hr
  exact ⟨w.basis.n,w.basis.y,w.basis.row_independent,hr,
    ⟨_,mul_le_mul_of_nonneg_right hcost (Data.HasLogBound.pos D).le,w.index⟩,w.covolume⟩

/-- Conditional exact old family theorem. Does not add positive rank or
physical metric assumptions to the original target. -/
theorem m48_exact_short_of_enough_normalization (D : Data P)
    (hN : Nonempty (M48Normalization D)) (henough : ExactEnough D) : ExactShort D := by
  obtain ⟨N⟩ := hN
  obtain ⟨_,_,t,ht,hr⟩ := henough
  obtain ⟨w⟩ := m48_short_witness D N t
  exact m48_exact_short_of_witness D t w ht hr

end Zeta23Arithmetic.Research.Step4Compression.Continuation
