import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35OrbitAverage
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35PhysicalBlocks
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35PhysicalEnergy
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43Grouping
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CommonBasis
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43OrbitMatrixCore

/-! Assemble the actual physical eigencopies using the archived M43 construction.
The retained arithmetic providers are attributed to Alpöge / Claude /
Anthropic, Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207. -/

noncomputable section
open Module Matrix Finset Submodule LinearMap OrthonormalBasis
open scoped InnerProductSpace Matrix BigOperators Fint

open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3
namespace Data
variable {P} (D : Data P)

set_option synthInstance.maxHeartbeats 200000 in
/-- Construct the full stronger physical block witness, including genuine
irreducibility and inequivalence. The old witness is not a premise. -/
lemma m43_actual_blocks_candidate : Nonempty D.M35PhysicalBlocks := by
  classical
  let V := D.m35LiftedRows
  let rho := D.m35PhysicalRep
  let A := D.m35PhysicalMean
  obtain ⟨S,hS,horth,hsup⟩ := m43_split_eigencopies rho D.m35_physical_unitary A
    D.m35_physical_mean_symmetric D.m35_physical_mean_commutes (⊤ : Submodule ℂ V)
    (by intro g x hx; trivial) (by intro x hx; trivial)
  let J := ↥S
  let F : J → Submodule ℂ V := Subtype.val
  have hI (j : J) : M35IrreducibleIn rho (F j) := (hS j.1 j.2).1
  have hE (j : J) : ∃ t : ℝ,∀ x∈F j,A x=(t:ℂ) • x := (hS j.1 j.2).2
  choose theta htheta using hE
  let R (j : J) := m43Restrict rho (F j) (hI j).2.1
  have hr (j : J) (g : D.G) (x : F j) : (R j g x:V)=rho g x := rfl
  have hu (j : J) (g : D.G) (x y : F j) : ⟪R j g x,R j g y⟫_ℂ=⟪x,y⟫_ℂ :=
    D.m35_physical_unitary g x y
  have hd (j : J) : 0<finrank ℂ (F j) :=
    Nat.pos_of_ne_zero (fun h => (hI j).1 (Submodule.finrank_eq_zero.mp h))
  obtain ⟨B⟩ := m43_group_copies F R hu (fun j=>m43_restricted_irreducible rho (F j) (hI j)) hd
  have ho (j k : J) (hne : j≠k) : F j≤(F k)ᗮ :=
    horth j.1 j.2 k.1 k.2 (fun h=>hne (Subtype.ext h))
  have ht : (⨆ j : J,F j)=⊤ := by
    apply top_unique
    rw [←hsup]
    exact iSup_le fun L=>iSup_le fun h=>le_iSup F ⟨L,h⟩
  let basis0 := m43Basis B ho ht
  have hcard : Fintype.card (M43Labels B)=D.rowDim :=
    (Module.finrank_eq_card_basis basis0.toBasis).symm.trans D.m35_lifted_dim
  let idx : M43Labels B ≃ Fin D.rowDim := Fintype.equivFinOfCardEq hcard
  let basis := basis0.reindex idx
  have hv (a : M43Labels B) : basis (idx a)=m43Vector B a := by
    simp [basis,basis0,m43_basis_apply]
  let localBasis (b : Fin B.r) : OrthonormalBasis (Fin (m43Dim B b)) ℂ (F (B.rep b)) :=
    stdOrthonormalBasis ℂ (F (B.rep b))
  let v (b : Fin B.r) (i : Fin (B.m b)) := theta (B.copies ⟨b,i⟩)
  let U (s : D.G) := m43Matrix basis (rho s)
  let Q (s : D.G) := m43Matrix basis (m35OrbitProj rho D.m35PhysicalRange s)
  have hAeig (j : Fin D.rowDim) : A (basis j)=(v (idx.symm j).1 (idx.symm j).2.2:ℂ) • basis j := by
    obtain ⟨a,rfl⟩ := idx.surjective j
    rw [hv,idx.symm_apply_apply]
    exact m43_vector_eigen B A theta htheta a
  refine ⟨{
    coord := m43Coord basis
    r := B.r
    d := m43Dim B
    m := B.m
    idx := idx
    theta := v
    Q := Q
    U := U
    blockRep := fun b s=>m43Matrix (localBasis b) (R (B.rep b) s)
    dim_pos := fun b=>hd (B.rep b)
    inner_eq := m43_coord_inner basis
    norm_eq := m43_coord_norm basis
    actual_projection := ?_
    actual_rep := fun s x=>m43_matrix_action basis (rho s) x
    one := ?_
    mul := ?_
    unitary := ?_
    covariance := m43_matrix_covariance basis rho D.m35_physical_unitary D.m35PhysicalRange
    irreducible := ?_
    inequivalent := ?_
    block_matches := ?_
    copy_invariant := ?_
    diagonal := ?_
    energy_diagonal := ?_ }⟩
  · intro s
    letI : AddCommGroup D.ramifiedColumns := Module.addCommMonoidToAddCommGroup ℂ
    have H := m43_matrix_projection basis (D.m35PhysicalRange.map (rho s))
    change IsRangeProjection (m43Matrix basis
      ((D.m35PhysicalRange.map (rho s)).starProjection.toLinearMap))
      ((D.projectedPoincare s).range.map ((D.m35LiftEquiv.trans (m43Coord basis)).toLinearMap))
    have hmap : (D.m35LiftEquiv.trans (m43Coord basis)).toLinearMap =
        (m43Coord basis).toLinearMap.comp D.m35LiftMap := by
      apply LinearMap.ext
      intro x
      rfl
    rw [hmap, Submodule.map_comp, D.m35_physical_range_covariance s]
    exact H
  · simp [U,m43_matrix_one]
  · intro s t
    change m43Matrix basis (rho (s*t))=m43Matrix basis (rho s)*m43Matrix basis (rho t)
    rw [map_mul]
    exact m43_matrix_mul basis _ _
  · intro s
    have H := m43_matrix_unitary basis rho D.m35_physical_unitary s
    have hdec : Classical.decEq (Fin D.rowDim) = instDecidableEqFin D.rowDim :=
      Subsingleton.elim _ _
    first
    | exact H
    | rw [hdec]
      exact H
  · intro b
    exact m43_matrix_irreducible (localBasis b) (R (B.rep b))
      (m43_restricted_irreducible rho (F (B.rep b)) (hI (B.rep b)))
  · intro b c hne
    exact m43_matrix_inequivalent (localBasis b) (localBasis c) _ _ (B.distinct c b hne.symm)
  · intro b i s v w
    change m43Matrix basis (rho s) (idx ⟨b,(v,i)⟩) (idx ⟨b,(w,i)⟩) =
      m43Matrix (localBasis b) (R (B.rep b) s) v w
    calc
      _ = ⟪m43Vector B ⟨b,v,i⟩,rho s (m43Vector B ⟨b,w,i⟩)⟫_ℂ := by
        simp only [m43_matrix_entry,hv]
      _ = _ := (m43_vector_block_entry B rho hr b i s v w).trans
        (m43_matrix_entry (localBasis b) (R (B.rep b) s) v w).symm
  · intro b i s
    let L := F (B.copies ⟨b,i⟩)
    let I : Finset (Fin D.rowDim) := Finset.univ.image (fun w : Fin (m43Dim B b)=>idx ⟨b,(w,i)⟩)
    have hm (j : Fin D.rowDim) (hj : j∈I) : basis j∈L := by
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hj
      rw [hv]
      exact (B.iso b i _).2
    have hperp (j : Fin D.rowDim) (hj : j∉I) : basis j∈Lᗮ := by
      obtain ⟨a,rfl⟩ := idx.surjective j
      have hneq : m43Copy B a≠B.copies ⟨b,i⟩ := by
        intro H
        have he := B.copies.injective H
        rcases a with ⟨c,w,k⟩
        cases he
        exact hj (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩)
      rw [hv]
      exact ho _ _ hneq (B.iso a.1 a.2.2 _).2
    have hmask : m43Matrix basis L.starProjection.toLinearMap=m35CopyMask idx b i := by
      refine (m43_matrix_mask basis L I hm hperp).trans ?_
      ext j k
      by_cases h : j = k
      · subst k
        simp only [Matrix.diagonal_apply, m35CopyMask, I, if_pos rfl,
          Finset.mem_image, Finset.mem_univ, true_and]
        try (split <;> split <;> simp_all)
      · simp [Matrix.diagonal_apply, m35CopyMask, h]
    rw [←hmask]
    exact m43_invariant_copy_matrix basis rho D.m35_physical_unitary L (hI _).2.1 s
  · intro a a'
    change averageProjection Q (idx a) (idx a')=_
    letI : DecidableEq (Fin D.rowDim) := instDecidableEqFin D.rowDim
    rw [m43_matrix_mean basis rho D.m35PhysicalRange,
      m43_matrix_eigen_diagonal basis A _ hAeig]
    by_cases h : a=a'
    · subst a'
      simp [Matrix.diagonal_apply, idx.symm_apply_apply] <;>
        exact congrArg (fun c : M43Labels B => v c.1 c.2.2) (idx.symm_apply_apply a)
    · have h' : idx a ≠ idx a' := fun hh => h (idx.injective hh)
      simp [Matrix.diagonal_apply, h, h']
  · intro x
    rw [←D.m35_physical_mean_energy]
    exact m43_diagonal_energy basis A _ hAeig x
end Data
