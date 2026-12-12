import Zeta23Arithmetic.New.Core.ModuleIndex

/-! Local determinant price for a projected image with finitely many
denominator generators. The inputs describe generators modulo integral rows.
The exponent follows from the actual determinant definition of IndexDvd. -/

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

open Submodule Matrix
variable {O U V : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
  [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]

/-- Each generator may have its own denominator. The determinant price is
the sum of its local exponents, even for dependent generators. -/
theorem projected_index_dvd_of_generator_exponents (M N : Submodule O V) (π : O)
    {r : ℕ} (h : Fin r → ℕ) (g : (Fin r → O) →ₗ[O] V) (hgen : M ≤ (⊤ : Submodule O _).map g ⊔ N)
    (hclear : ∀ j, π^(h j) • g (Pi.basisFun O (Fin r) j) ∈ N) :
    IndexDvd M N (π^(∑ j, h j)) := by
  classical
  let A : Matrix (Fin r) (Fin r) O := diagonal fun j => π^(h j)
  have hdet : A.det = π^(∑ j, h j) := by
    dsimp [A]
    rw [det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hmap : (⊤ : Submodule O _).map A.mulVecLin ≤ N.comap g := by
    rintro _ ⟨v, _, rfl⟩
    change g (A.mulVecLin v) ∈ N
    rw [← (Pi.basisFun O (Fin r)).sum_repr (A.mulVecLin v), map_sum]
    apply N.sum_mem
    intro j _
    rw [map_smul]
    change (A.mulVecLin v j) • g (Pi.basisFun O (Fin r) j) ∈ N
    rw [show A.mulVecLin v j = π^(h j) * v j from mulVec_diagonal (fun k : Fin r => π^(h k)) v j, mul_comm, mul_smul]
    exact N.smul_mem _ (hclear j)
  exact (IndexDvd.of_det_dvd hdet.dvd hmap).map g hgen (Submodule.map_comap_le _ _)

/-- The uniform-height specialization prices r generators cleared by π^h. -/
theorem projected_index_dvd_of_generators (M N : Submodule O V) (π : O)
    (r h : ℕ) (g : (Fin r → O) →ₗ[O] V) (hgen : M ≤ (⊤ : Submodule O _).map g ⊔ N)
    (hclear : ∀ j, π^h • g (Pi.basisFun O (Fin r) j) ∈ N) : IndexDvd M N (π^(h*r)) := by
  simpa [Nat.mul_comm] using projected_index_dvd_of_generator_exponents M N π
    (fun _ : Fin r => h) g hgen hclear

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
