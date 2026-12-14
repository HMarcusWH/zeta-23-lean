import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix

/-!
R3-03 follow-up: the literal original short carrier at the least admissible
cardinality. Independent expectations were frozen before this body at
a3fd5ec131e55460bbeb30cff2b484668a67bdbe.

The original canonical IsShort carrier, hybrid rational scale and selected
translate set are fixed before the common finite column basis and its row
prefix. Fin.castLE truncates the existing tagged basis; no cost ordering or
new greedy theorem is used. Every complex embedding retains the original
sharp norm estimate. No arithmetic index or scientific acceptance follows.

The first proof exposes the canonical-carrier norm calculation already in
Data.hybrid_short_norm. The ordinary seesaw, short-column and norm inputs
retain Alpöge / Claude / Anthropic attribution, lsernau/grh-lean commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0. No old short_forms or
final marked-index supplier is used as a proof term in these bodies.
Full transitive dependency qualification remains a separate requirement.

All three declarations are CANDIDATE_UNCOMPILED.
-/
noncomputable section
open Finset Module LinearMap Submodule Real Parameters LevelPlaces.LevelForm
open scoped BigOperators Classical

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Expose the original sharp norm estimate on the literal canonical short
carrier, keeping the rational scale and every complex embedding explicit. -/
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem original_short_norm {P : Parameters} (D : Data P) (q : ℚ) (hq : 0 < q)
    (hlog : log q + log P.d ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      (D.retainedScaleExponent l : ℝ) * log l)
    (φ : D.ramifiedColumns) (hφ : IsShort D.budget.exp φ.1.1)
    (s : D.G) (σ : ℂ ≃+* ℂ) :
    (D.Θ 1 (m48ScaledMap D q s φ)).normSqAt σ ≤
      exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d) := by
  have el := (le_sub_iff_add_le).mpr hlog
  choose Ψ G S using D.seesaw.choose_spec
  unfold Data.retainedScaleExponent at el
  change (D.Θ 1 (((q : ℂ) • D.projectedPoincare s) φ)).normSqAt σ ≤ _
  exact (map_smul (D.projectedPoincare s) .. ▸ Data.normSqAt_goodProjTranslate_le
    (S .. ▸ Data.weylNormSq_Bmu_le (B := 2 * log q + D.budget)
    (G 1) (by simpa [two_mul, exp_add, exp_log, hq, sq] using hφ.2 σ ·) ·)).trans (by
      grw [el, Data.heightPerRow_le, Int.floor_le]
      simp [sub_mul, -mem_filter, -union_singleton]
      grw [D.sum_allowedLoss_mul_log_le]; ring; simpa using D.le_of_hasLogBound)

/-- One fixed original rational scale and translate set support exactly
ceil((1-4/b²) rowDim) independent rows. The common finite column basis is
chosen inside the canonical original short carrier, before all local data.
The theorem includes a zero target; it adds no positivity premise. -/
theorem fixed_original_target_prefix {P : Parameters} (D : Data P)
    (q : ℚ) (hq : 0 < q)
    (hlog : log q + log P.d ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      (D.retainedScaleExponent l : ℝ) * log l)
    (hscale : ∀ l [Fact l.Prime],
      ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l)
    (t : Finset D.G)
    (hcount : (t.card : ℝ) * finrank ℂ D.Column ≤
      5 * D.rowDim * log (1+D.b^2))
    (hnear : (1-4/D.b^2)*D.rowDim ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)) :
    ∃ (m : ℕ) (a : Fin m → D.ramifiedColumns) (w : M48SelectedPrefix D),
      m = finrank ℂ D.ramifiedColumns ∧
      (∀ j, IsShort D.budget.exp (a j).1.1) ∧
      span ℂ (Set.range a) = ⊤ ∧ LinearIndependent ℂ a ∧
      w.q = q ∧ w.t = t ∧ w.n = Nat.ceil ((1-4/D.b^2)*D.rowDim) ∧
      (∀ i, ∃ s ∈ t, ∃ j, w.y i = m48ScaledMap D q s (a j)) ∧
      (∀ i (σ : ℂ ≃+* ℂ), (D.Θ 1 (w.y i)).normSqAt σ ≤
        exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)) ∧
      (∀ σ, covolumeSq (D.Θ 1 ∘ w.y) σ ≤
        exp (w.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d))) := by
  classical
  letI : AddCommGroup D.ramifiedColumns := m48RamifiedColumnsAddCommGroup D
  letI : Module.Finite ℂ D.Column := Module.Finite.equiv D.columnCoords.symm
  letI : Module.Finite ℂ D.ramifiedColumns := Module.Finite.range (D.ramifyingOp univ)
  let S : Set D.ramifiedColumns := {φ | IsShort D.budget.exp φ.1.1}
  have hspan : span ℂ S = ⊤ := D.span_short_ramifiedColumns
  have hintegral : S ⊆ D.integralRamified := by
    intro φ hφ l _ _
    exact ⟨φ.1.2, hφ.1 l⟩
  obtain ⟨A⟩ := m48_tagged_basis_exists (m48ScaledMap D q) t S hspan
  have hR (s : D.G) := m48_scaled_range D q hq s
  have ho : span ℂ (Set.range A.y) = ⨆ s ∈ t, (D.projectedPoincare s).range := by
    rw [A.row_span_original]
    simp_rw [hR]
  have hdim : A.n = finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) :=
    A.row_dim_original.trans
      (congrArg (fun K : Submodule ℂ D.rows => finrank ℂ ↥K)
        (A.row_span_original.symm.trans ho))
  let n₀ := Nat.ceil ((1-4/D.b^2)*D.rowDim)
  have hna : (1-4/D.b^2)*D.rowDim ≤ (A.n : ℝ) := by
    simpa only [hdim] using hnear
  have hn : n₀ ≤ A.n := Nat.ceil_le.mpr hna
  let e : Fin n₀ → Fin A.n := Fin.castLE hn
  have he : Function.Injective e := Fin.castLE_injective hn
  let y : Fin n₀ → D.rows := A.y ∘ e
  have hy : LinearIndependent ℂ y := A.row_independent.comp _ he
  have hcol : ∀ j, IsShort D.budget.exp (A.a j).1.1 := A.column_mem
  have htags (i : Fin n₀) : ∃ s ∈ t, ∃ j,
      y i = m48ScaledMap D q s (A.a j) := by
    exact ⟨(A.tag (e i)).1, A.tag_mem (e i), (A.tag (e i)).2, A.row_eq (e i)⟩
  have hmem (i : Fin n₀) : y i ∈ Set.image2
      (fun s φ => m48ScaledMap D q s φ) (t : Set D.G) D.integralRamified := by
    obtain ⟨s, hs, j, hj⟩ := htags i
    exact ⟨s, hs, A.a j, hintegral (A.column_mem j), hj.symm⟩
  have hnorm (i : Fin n₀) (σ : ℂ ≃+* ℂ) : (D.Θ 1 (y i)).normSqAt σ ≤
      exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d) := by
    obtain ⟨s, _, j, hj⟩ := htags i
    rw [hj]
    exact original_short_norm D q hq hlog (A.a j) (hcol j) s σ
  have hsharp (σ : ℂ ≃+* ℂ) : covolumeSq (D.Θ 1 ∘ y) σ ≤
      exp (n₀*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)) := by
    exact covolumeSq_le (fun i => hnorm i σ)
  let w : M48SelectedPrefix D := {
    q := q
    q_pos := hq
    scale := hscale
    t := t
    count := hcount
    n := n₀
    y := y
    independent := hy
    near := Nat.le_ceil _
    member := hmem
    covolume := fun σ => (hsharp σ).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg P.d)))
        (Nat.cast_nonneg _))) }
  exact ⟨A.m, A.a, w, A.column_dim, hcol, A.column_span, A.column_independent,
    rfl, rfl, rfl, htags, hnorm, hsharp⟩

/-- Specialize the fixed-carrier construction to the original actual scale
and actual enough-forms witnesses. No local index input is introduced. -/
theorem original_target_prefix_exists {P : Parameters} (D : Data P) :
    ∃ (m : ℕ) (a : Fin m → D.ramifiedColumns) (w : M48SelectedPrefix D),
      m = finrank ℂ D.ramifiedColumns ∧
      (∀ j, IsShort D.budget.exp (a j).1.1) ∧
      span ℂ (Set.range a) = ⊤ ∧ LinearIndependent ℂ a ∧
      w.n = Nat.ceil ((1-4/D.b^2)*D.rowDim) ∧
      (∀ i, ∃ s ∈ w.t, ∃ j, w.y i = m48ScaledMap D w.q s (a j)) ∧
      (∀ i (σ : ℂ ≃+* ℂ), (D.Θ 1 (w.y i)).normSqAt σ ≤
        exp (D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d)) ∧
      (∀ σ, covolumeSq (D.Θ 1 ∘ w.y) σ ≤
        exp (w.n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget-2*log P.d))) := by
  obtain ⟨_, _, t, hcount, hnear⟩ := D.m47_exact_enough_candidate
  obtain ⟨q, hq, hlog, hscale⟩ := D.exists_hybrid_rational_scale
  obtain ⟨m, a, w, hm, ha, hspan, hind, hwq, hwt, hn, htags, hnorm, hsharp⟩ :=
    fixed_original_target_prefix D q hq hlog hscale t hcount hnear
  refine ⟨m, a, w, hm, ha, hspan, hind, hn, ?_, hnorm, hsharp⟩
  simpa only [hwq, hwt] using htags

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
