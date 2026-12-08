import Zeta23Arithmetic.New.Core.ModuleIndex

/-! Local determinant price for a projected image with finitely many
denominator generators. The inputs describe generators modulo integral rows.
The exponent follows from the actual determinant definition of IndexDvd. -/

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

open Submodule Matrix
variable {O U V : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
  [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]

/-- At one place the loss exponent is h*r. A presentation of the image
modulo integral rows by r generators is sufficient, including r = 0. -/
theorem projected_index_dvd_of_generators (M N : Submodule O V) (π : O)
    (r h : ℕ) (g : (Fin r → O) →ₗ[O] V) (hgen : M ≤ (⊤ : Submodule O _).map g ⊔ N)
    (hclear : ∀ j, π^h • g (Pi.basisFun O (Fin r) j) ∈ N) : IndexDvd M N (π^(h*r)) := by
  classical
  let A : Matrix (Fin r) (Fin r) O := diagonal fun _ => π^h
  have hdet : A.det = π^(h*r) := by simp [A, det_diagonal, pow_mul]
  have hmap : (⊤ : Submodule O _).map A.mulVecLin ≤ N.comap g := by
    rintro _ ⟨v, _, rfl⟩
    have mulv : A.mulVecLin v = π^h • v := by
      funext i
      exact mulVec_diagonal (fun _ : Fin r => π^h) v i
    change g (A.mulVecLin v) ∈ N
    rw [mulv, map_smul]
    have hy : π^h • g v = ∑ j : Fin r, ((Pi.basisFun O (Fin r)).repr v j) •
        (π^h • g (Pi.basisFun O (Fin r) j)) := by
      conv_lhs => rw [← (Pi.basisFun O (Fin r)).sum_repr v]
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_comm]
    rw [hy]
    exact N.sum_mem fun j _ => N.smul_mem _ (hclear j)
  exact (IndexDvd.of_det_dvd hdet.dvd hmap).map g hgen (Submodule.map_comap_le _ _)

/-- The same determinant bound applies to each translate before the finite
union. The cardinality charges each translate once, independently of the
length and dependence of a caller's finite family. -/
theorem translated_index_dvd_of_generators {ι : Type*} (M : Submodule O U)
    (N : Submodule O V) (f : ι → U →ₗ[O] V) (π : O) (r h : ℕ)
    (g : ι → (Fin r → O) →ₗ[O] V)
    (hgen : ∀ i, M.map (f i) ≤ (⊤ : Submodule O _).map (g i) ⊔ N)
    (hclear : ∀ i j, π^h • g i (Pi.basisFun O (Fin r) j) ∈ N) (t : Finset ι) :
    IndexDvd (span O (Set.image2 (f ·) t M ∪ N)) N (π^(h*r*t.card)) := by
  have hi (i : ι) : IndexDvd M (N.comap (f i)) (π^(h*r)) :=
    (projected_index_dvd_of_generators _ N π r h (g i) (hgen i) (hclear i)).comap (f i)
      (Submodule.le_comap_map _ _) (fun _ _ hmem => hmem)
  simpa only [pow_mul π (h*r) t.card] using IndexDvd.sup hi t

end Zeta23Arithmetic.Research.Step4Compression.Continuation
