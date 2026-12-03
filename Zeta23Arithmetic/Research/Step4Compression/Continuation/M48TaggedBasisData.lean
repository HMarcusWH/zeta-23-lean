import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Shared data for the tagged basis in the M48 research package. -/

noncomputable section
open Module Finset Submodule LinearMap

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {I C W : Type*} [AddCommGroup C] [Module ℂ C] [Module.Finite ℂ C]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- Constructive data: a fixed common column basis, original selected
translate set, independent row basis with explicit tags, and the actual
used translate set. The fields state exact span equality on both sets. -/
structure M48TaggedBasis (B : I → C →ₗ[ℂ] W) (S : Set C) (t : Finset I) where
  m : ℕ
  a : Fin m → C
  column_dim : m = finrank ℂ C
  column_mem : ∀ i, a i ∈ S
  column_span : span ℂ (Set.range a) = ⊤
  column_independent : LinearIndependent ℂ a
  n : ℕ
  y : Fin n → W
  tag : Fin n → I × Fin m
  used : Finset I
  tag_mem : ∀ j, (tag j).1 ∈ t
  row_eq : ∀ j, y j = B (tag j).1 (a (tag j).2)
  tag_injective : Function.Injective tag
  row_independent : LinearIndependent ℂ y
  used_iff : ∀ s, s ∈ used ↔ ∃ j, (tag j).1 = s
  used_subset : used ⊆ t
  used_card_le_original : used.card ≤ t.card
  used_card_le_rows : used.card ≤ n
  row_dim_original : n = finrank ℂ ↥(⨆ s ∈ t, (B s).range)
  row_dim_used : n = finrank ℂ ↥(⨆ s ∈ used, (B s).range)
  row_span_original : span ℂ (Set.range y) = ⨆ s ∈ t, (B s).range
  row_span_used : span ℂ (Set.range y) = ⨆ s ∈ used, (B s).range

end Zeta23Arithmetic.Research.Step4Compression.Continuation
