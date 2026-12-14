import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
R3 S34+: a basis can saturate a prescribed shallow subset while keeping
the entire original span. No local family is chosen separately per prime.
The statements have independent literal fixtures frozen by the coordinator
before this candidate. This module has no arithmetic supplier premise.
-/

noncomputable section
open scoped Classical BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus

theorem finite_two_tier_basis {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (E F : Finset V) (hFE : F ⊆ E) :
    ∃ B : Finset V, B ⊆ E ∧ LinearIndepOn ℂ id (B : Set V) ∧
      Submodule.span ℂ (B : Set V) = Submodule.span ℂ (E : Set V) ∧
      (B ∩ F).card = Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) := by
  classical
  obtain ⟨A, hAF, _hAcard, hAspan, hAli⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℂ (F : Set V)
  have hAE : (A : Set V) ⊆ (E : Set V) := fun _ hx => hFE (hAF hx)
  obtain ⟨B, hBE, hAB, hEspan, hBli⟩ :=
    exists_linearIndepOn_id_extension hAli hAE
  have hBfinite : B.Finite := E.finite_toSet.subset hBE
  let Bf : Finset V := hBfinite.toFinset
  have hBf : (Bf : Set V) = B := hBfinite.coe_toFinset
  have hBfE : Bf ⊆ E := by
    intro x hx
    apply hBE
    have hx' : x ∈ (Bf : Set V) := hx
    rwa [hBf] at hx'
  have hBfli : LinearIndepOn ℂ id (Bf : Set V) := by
    simpa only [hBf] using hBli
  have hfull : Submodule.span ℂ (Bf : Set V) =
      Submodule.span ℂ (E : Set V) := by
    apply le_antisymm
    · exact Submodule.span_mono hBfE
    · apply Submodule.span_le.mpr
      simpa only [hBf] using hEspan
  have hinter : Submodule.span ℂ ((Bf ∩ F : Finset V) : Set V) =
      Submodule.span ℂ (F : Set V) := by
    apply le_antisymm
    · apply Submodule.span_mono
      intro x hx
      exact (Finset.mem_inter.mp hx).2
    · rw [← hAspan]
      apply Submodule.span_mono
      intro x hx
      apply Finset.mem_inter.mpr
      refine ⟨?_, hAF hx⟩
      have hxB := hAB hx
      rwa [← hBf] at hxB
  have hli : LinearIndepOn ℂ id ((Bf ∩ F : Finset V) : Set V) :=
    hBfli.mono (fun _ hx => (Finset.mem_inter.mp hx).1)
  have hc := (finrank_span_finset_eq_card hli).symm
  rw [hinter] at hc
  exact ⟨Bf, hBfE, hBfli, hfull, hc⟩

theorem finite_two_tier_cost {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Finite ℂ V] (E F : Finset V) (hFE : F ⊆ E)
    (cost : V → ℝ) (τ H : ℝ)
    (hF : ∀ x ∈ F, cost x ≤ τ) (hE : ∀ x ∈ E, cost x ≤ H) :
    ∃ B : Finset V, B ⊆ E ∧ LinearIndepOn ℂ id (B : Set V) ∧
      Submodule.span ℂ (B : Set V) = Submodule.span ℂ (E : Set V) ∧
      (B ∩ F).card = Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) ∧
      ∑ x ∈ B, cost x ≤
        (Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) : ℝ) * τ +
        ((Module.finrank ℂ ↥(Submodule.span ℂ (E : Set V)) : ℝ) -
          (Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) : ℝ)) * H := by
  classical
  obtain ⟨B, hBE, hBli, hspan, hcardF⟩ := finite_two_tier_basis E F hFE
  refine ⟨B, hBE, hBli, hspan, hcardF, ?_⟩
  have hcardB : B.card = Module.finrank ℂ ↥(Submodule.span ℂ (E : Set V)) := by
    have hc := (finrank_span_finset_eq_card hBli).symm
    rwa [hspan] at hc
  have hdiff : ((B \ F).card : ℝ) =
      (Module.finrank ℂ ↥(Submodule.span ℂ (E : Set V)) : ℝ) -
        (Module.finrank ℂ ↥(Submodule.span ℂ (F : Set V)) : ℝ) := by
    have hc : ((B \ F).card : ℝ) + ((B ∩ F).card : ℝ) = (B.card : ℝ) := by
      simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ℝ))
        (Finset.card_sdiff_add_card_inter B F)
    rw [hcardF, hcardB] at hc
    exact (eq_sub_iff_add_eq).mpr hc
  calc
    (∑ x ∈ B, cost x) =
        (∑ x ∈ B \ F, cost x) + ∑ x ∈ B ∩ F, cost x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B F), Finset.sdiff_union_inter]
    _ ≤ ((B \ F).card : ℝ) * H + ((B ∩ F).card : ℝ) * τ := by
      apply add_le_add
      · calc
          (∑ x ∈ B \ F, cost x) ≤ ∑ _x ∈ B \ F, H :=
            Finset.sum_le_sum (fun x hx => hE x (hBE (Finset.mem_sdiff.mp hx).1))
          _ = _ := by simp
      · calc
          (∑ x ∈ B ∩ F, cost x) ≤ ∑ _x ∈ B ∩ F, τ :=
            Finset.sum_le_sum (fun x hx => hF x (Finset.mem_inter.mp hx).2)
          _ = _ := by simp
    _ = _ := by rw [hdiff, hcardF, add_comm]

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
