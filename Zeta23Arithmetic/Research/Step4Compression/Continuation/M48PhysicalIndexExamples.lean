import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48PhysicalIndexTransfer
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix

/-! Actual selected-prefix call site. The family, scale and translate set are
the caller's existing witness. This supplies local matrices and their measured
prices; it does not prove the global selected cap or replace its owner. -/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Data
variable {P : Parameters} (D : Data P)

theorem m48_selected_marked_pivot_matrix (w : M48SelectedPrefix D)
    {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ (m48ExceptionalPlaces D).erase D.N) :
    ∃ v : Fin w.n → ℕ, (∀ i, v i ≤ D.jetCeil p) ∧
      (∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ i, D.Θ ϑ ((p : embValRing)^(v i) • w.y i) ∈ integralForms ι) ∧
      ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∃ J : Finset (Fin w.n),
          (∀ i ∈ J, D.Θ ϑ (w.y i) ∉ integralForms ι) ∧
          LinearIndependent ℂ (fun j : J => w.y j) ∧
          ∃ A : Matrix (Fin w.n) (Fin w.n) embValRing,
            A.det = (p : embValRing)^(∑ j : J, min (v j) (D.m48ProjectedClearance p)) ∧
            Real.exp (-((∑ j : J, min (v j) (D.m48ProjectedClearance p) : ℕ) : ℝ)
              * Real.log (p : ℝ)) ≤ ‖ιₚ A.det‖ ∧
            ∀ i, D.Θ ϑ (∑ k, A i k • w.y k) ∈ integralForms ι := by
  have hne := (Finset.mem_erase.mp hp).1
  have hm := (Finset.mem_erase.mp hp).2
  have hin := (Finset.mem_filter.mp hm).1
  have hns : p ∈ D.nonsplitPrimes := by
    rcases Finset.mem_insert.mp hin with hN | hs
    · exact (hne hN).elim
    · exact (Finset.mem_filter.mp hs).1
  exact D.m48_marked_family_pivot_matrix ι hns (w.scale p) w.t w.y w.member

end Data
