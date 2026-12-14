import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48TaggedBasisData

/-! M48 generic tagged basis extraction over finite-dimensional complex
vector spaces. Both basis choices precede any embedding data. -/
noncomputable section
open Module Finset Submodule LinearMap
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {I C W : Type*} [AddCommGroup C] [Module ℂ C] [Module.Finite ℂ C]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- The selected translated ranges are exactly the span of images of any
spanning column set. No topology or isometry assumption is needed. -/
theorem m48_span_translates (B : I → C →ₗ[ℂ] W) (t : Finset I)
    (S : Set C) (hS : span ℂ S = ⊤) :
    span ℂ (Set.image2 (fun s x => B s x) (t : Set I) S) =
      ⨆ s ∈ t, (B s).range := by
  let F : Submodule ℂ W := ⨆ s ∈ t, (B s).range
  let Y : Set W := Set.image2 (fun s x => B s x) (t : Set I) S
  change span ℂ Y = F
  apply le_antisymm
  · apply span_le.mpr
    rintro z ⟨s,hs,x,hx,rfl⟩
    exact (le_iSup_of_le s (le_iSup_of_le hs le_rfl) : (B s).range ≤ F)
      (LinearMap.mem_range_self (B s) x)
  · apply iSup_le
    intro s
    apply iSup_le
    intro hs
    rintro z ⟨x,rfl⟩
    have hsub : span ℂ S ≤ (span ℂ Y).comap (B s) := by
      apply span_le.mpr
      intro u hu
      exact subset_span ⟨s,hs,u,hu,rfl⟩
    exact hsub (by rw [hS]; trivial : x ∈ span ℂ S)

/-- A single finite column basis suffices for all translates. Select an
independent row basis from its actual images; discard unused translates.
Works for an empty selected span and for noninjective maps. -/
theorem m48_tagged_basis_exists (B : I → C →ₗ[ℂ] W) (t : Finset I)
    (S : Set C) (hS : span ℂ S = ⊤) : Nonempty (M48TaggedBasis B S t) := by
  classical
  let m := finrank ℂ ↥(span ℂ S)
  obtain ⟨a,ha,ha_span,ha_ind⟩ := exists_fun_fin_finrank_span_eq ℂ S
  have hm : m = finrank ℂ C := by dsimp [m]; rw [hS,finrank_top]
  have ha_top : span ℂ (Set.range a) = ⊤ := ha_span.trans hS
  let Y : Set W := Set.image2 (fun s x => B s x) (t : Set I) (Set.range a)
  have hY : span ℂ Y = ⨆ s ∈ t, (B s).range :=
    m48_span_translates B t (Set.range a) ha_top
  let n := finrank ℂ ↥(span ℂ Y)
  obtain ⟨y,hy,hy_span,hy_ind⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  have hlabel : ∀ j : Fin n, ∃ p : I × Fin m, p.1 ∈ t ∧ y j = B p.1 (a p.2) := by
    intro j
    obtain ⟨s,hs,x,hx,he⟩ := hy j
    obtain ⟨i,rfl⟩ := hx
    exact ⟨(s,i),hs,he.symm⟩
  choose tag htag hrow using hlabel
  let u : Finset I := Finset.univ.image (fun j : Fin n => (tag j).1)
  have hused (s : I) : s ∈ u ↔ ∃ j : Fin n, (tag j).1 = s := by
    simp [u,Finset.mem_image]
  have hsub : u ⊆ t := by
    intro s hs
    obtain ⟨j,rfl⟩ := (hused s).mp hs
    exact htag j
  have hu_card : u.card ≤ n := by
    simpa [u] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => (tag j).1))
  have hspan_t : span ℂ (Set.range y) = ⨆ s ∈ t, (B s).range := hy_span.trans hY
  have hspan_u : span ℂ (Set.range y) = ⨆ s ∈ u, (B s).range := by
    apply le_antisymm
    · apply span_le.mpr
      rintro x ⟨j,rfl⟩
      have hs : (tag j).1 ∈ u := (hused _).mpr ⟨j,rfl⟩
      rw [hrow j]
      exact (le_iSup_of_le (tag j).1 (le_iSup_of_le hs le_rfl) :
        (B (tag j).1).range ≤ ⨆ s ∈ u, (B s).range)
        (LinearMap.mem_range_self _ _)
    · rw [hspan_t]
      apply iSup_le
      intro s
      apply iSup_le
      intro hs
      exact le_iSup_of_le s (le_iSup_of_le (hsub hs) le_rfl)
  have hn_t : n = finrank ℂ ↥(⨆ s ∈ t, (B s).range) := by dsimp [n]; rw [hY]
  have hn_u : n = finrank ℂ ↥(⨆ s ∈ u, (B s).range) := by
    dsimp [n]
    rw [← hspan_u,hy_span]
  have ht_inj : Function.Injective tag := by
    intro j k h
    apply hy_ind.injective
    rw [hrow j,hrow k,h]
  exact ⟨{
    m := m
    a := a
    column_dim := hm
    column_mem := ha
    column_span := ha_top
    column_independent := ha_ind
    n := n
    y := y
    tag := tag
    used := u
    tag_mem := htag
    row_eq := hrow
    tag_injective := ht_inj
    row_independent := hy_ind
    used_iff := hused
    used_subset := hsub
    used_card_le_original := Finset.card_le_card hsub
    used_card_le_rows := hu_card
    row_dim_original := hn_t
    row_dim_used := hn_u
    row_span_original := hspan_t
    row_span_used := hspan_u }⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
