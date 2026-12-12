import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! M33: coarse residue-space counts used instead of projective-space
cardinality formulas. The DVR reduction and lattice path existence remain
separate source joins. Uncompiled. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Module
open scoped BigOperators

/-- A hyperplane is encoded by the coordinate values of a chosen nonzero
functional with that kernel. No division by q-1 is needed. -/
theorem m33_residue_hyperplanes_le (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Nat.card {H : Submodule F (Fin r → F) //
      finrank F ((Fin r → F) ⧸ H) = 1} ≤ (Fintype.card F)^r := by
  classical
  let X := {H : Submodule F (Fin r → F) // finrank F ((Fin r → F) ⧸ H) = 1}
  let e (H : X) : ((Fin r → F) ⧸ H.1) ≃ₗ[F] F :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using H.2)
  let L (H : X) : (Fin r → F) →ₗ[F] F := (e H).toLinearMap.comp H.1.mkQ
  let code (H : X) : Fin r → F := fun i => L H (Pi.single i 1)
  have hker (H : X) : (L H).ker = H.1 := by
    ext x
    rw [LinearMap.mem_ker]
    change e H (H.1.mkQ x) = 0 ↔ x ∈ H.1
    have he : e H (H.1.mkQ x) = 0 ↔ H.1.mkQ x = 0 := by
      rw [← (e H).map_zero]
      exact (e H).injective.eq_iff
    rw [he,← LinearMap.mem_ker,Submodule.ker_mkQ]
  have hinj : Function.Injective code := by
    intro H K h
    have he : L H = L K := by
      apply LinearMap.ext
      intro x
      have hx : x = ∑ i : Fin r, x i • Pi.single i (1:F) := by
        ext j
        simp [Pi.single_apply,Finset.sum_ite_eq']
      conv_lhs => rw [hx, map_sum]
      conv_rhs => rw [hx, map_sum]
      simp only [map_smul]
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun y : F => x i • y) (congrFun h i)
    apply Subtype.ext
    rw [← hker H,← hker K,he]
  have H := Nat.card_le_card_of_injective code hinj
  simpa [Nat.card_eq_fintype_card] using H

/-- A line is encoded by a chosen nonzero spanning vector. This is the
same coarse cardinality price as for hyperplanes. -/
theorem m33_residue_lines_le (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Nat.card {H : Submodule F (Fin r → F) // finrank F H = 1} ≤ (Fintype.card F)^r := by
  classical
  let X := {H : Submodule F (Fin r → F) // finrank F H = 1}
  have hne (H : X) : ∃ v : H.1, v ≠ 0 := by
    letI : Nontrivial H.1 := (Module.finrank_pos_iff).mp (by rw [H.2]; decide)
    exact exists_ne 0
  let v (H : X) : H.1 := Classical.choose (hne H)
  let code (H : X) : Fin r → F := (v H).1
  have hspan (H : X) : Submodule.span F {code H} = H.1 := by
    have hv := Classical.choose_spec (hne H)
    have ht : Submodule.span F {v H} = ⊤ :=
      (finrank_eq_one_iff_of_nonzero (v H) hv).mp H.2
    have hh := congrArg (Submodule.map H.1.subtype) ht
    simpa [code,Submodule.map_span] using hh
  have hinj : Function.Injective code := by
    intro H K he
    apply Subtype.ext
    rw [← hspan H,← hspan K,he]
  have H := Nat.card_le_card_of_injective code hinj
  simpa [Nat.card_eq_fintype_card] using H

end Zeta23Arithmetic.Research.Step4Compression.Continuation
