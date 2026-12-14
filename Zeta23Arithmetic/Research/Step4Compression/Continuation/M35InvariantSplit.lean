import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! M35 eigenvalue-first realization: finite-rank induction for genuine
invariant irreducible subspaces. No fabricated one-dimensional blocks.
Candidates only; matrix coordinate assembly remains a separate join. -/
noncomputable section
open Module Submodule Finset
open scoped InnerProductSpace
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {G W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

def M35Invariant (rho : G →* End ℂ W) (F : Submodule ℂ W) : Prop :=
  ∀ s x, x∈F → rho s x∈F

def M35IrreducibleIn (rho : G →* End ℂ W) (F : Submodule ℂ W) : Prop :=
  F≠⊥ ∧ M35Invariant rho F ∧ ∀ J : Submodule ℂ W,
    J≤F → M35Invariant rho J → J=⊥ ∨ J=F

/-- Pick a nonzero invariant subspace of smallest possible dimension
inside V. This is irreducibility of the actual action. -/
theorem m35_minimal_invariant (rho : G →* End ℂ W) (V : Submodule ℂ W)
    (hV : M35Invariant rho V) (hne : V≠⊥) :
    ∃ F : Submodule ℂ W, F≤V ∧ M35IrreducibleIn rho F := by
  classical
  let p (n : ℕ) := ∃ F : Submodule ℂ W, F≤V ∧ F≠⊥ ∧ M35Invariant rho F ∧ finrank ℂ F=n
  have hp : ∃ n,p n := ⟨finrank ℂ V,V,le_rfl,hne,hV,rfl⟩
  obtain ⟨F,hFV,hF,hInv,hDim⟩ := Nat.find_spec hp
  refine ⟨F,hFV,hF,hInv,?_⟩
  intro J hJF hJ
  by_cases h0 : J=⊥
  · exact Or.inl h0
  · right
    apply Submodule.eq_of_le_of_finrank_eq hJF
    apply le_antisymm (Submodule.finrank_mono hJF)
    rw [hDim]
    exact Nat.find_min' hp ⟨J,hJF.trans hFV,h0,hJ,rfl⟩

/-- Invariance of the orthogonal complement uses the true inverse group
action and simultaneous preservation of the physical inner product. -/
theorem m35_invariant_orthogonal (rho : G →* End ℂ W)
    (hU : ∀ s x y,⟪rho s x,rho s y⟫_ℂ=⟪x,y⟫_ℂ)
    (F : Submodule ℂ W) (hF : M35Invariant rho F) : M35Invariant rho Fᗮ := by
  intro s x hx z hz
  have hz' := hF s⁻¹ z hz
  have h0 := hx (rho s⁻¹ z) hz'
  have he : rho s (rho s⁻¹ z)=z := by
    rw [← Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  rw [←he,hU]
  exact h0

/-- Split V by a contained subspace and its orthogonal residual. -/
theorem m35_orthogonal_residual (V F : Submodule ℂ W) (hF : F≤V) :
    F⊔(V⊓Fᗮ)=V := by
  let _ : CompleteSpace F := FiniteDimensional.complete ℂ F
  apply le_antisymm (sup_le hF inf_le_left)
  intro x hx
  have hp : F.starProjection x∈F := F.starProjection_apply_mem x
  have hq : x-F.starProjection x∈V⊓Fᗮ :=
    ⟨V.sub_mem hx (hF hp),F.sub_starProjection_mem_orthogonal x⟩
  exact Submodule.mem_sup.mpr ⟨F.starProjection x,hp,x-F.starProjection x,hq,by abel⟩

/-- A nonzero removed summand strictly decreases the residual rank. -/
theorem m35_residual_rank_drop (V F : Submodule ℂ W) (hF : F≤V) (hne : F≠⊥) :
    finrank ℂ ↥(V⊓Fᗮ)<finrank ℂ V := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne inf_le_left
  intro hEq
  apply hne
  apply bot_unique
  intro x hx
  have hx' : x∈V⊓Fᗮ := by rw [hEq]; exact hF hx
  have hzero : ⟪x,x⟫_ℂ=0 := hx'.2 x hx
  simpa only [Submodule.mem_bot] using inner_self_eq_zero.mp hzero

/-- Genuine finite orthogonal splitting. The finite family is generated
inside V; no assertion about an arbitrary set of equal eigenvalues. -/
theorem m35_split_invariant (rho : G →* End ℂ W)
    (hU : ∀ s x y,⟪rho s x,rho s y⟫_ℂ=⟪x,y⟫_ℂ)
    (V : Submodule ℂ W) (hV : M35Invariant rho V) :
    ∃ S : Finset (Submodule ℂ W),
      (∀ F∈S,M35IrreducibleIn rho F) ∧
      (∀ F∈S,∀ J∈S,F≠J → F≤Jᗮ) ∧ (⨆ F∈S,F)=V := by
  classical
  induction hDim : finrank ℂ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hz : V=⊥
    · exact ⟨∅,by simp [hz]⟩
    · obtain ⟨F,hFV,hF⟩ := m35_minimal_invariant rho V hV hz
      let J := V⊓Fᗮ
      have hJ : M35Invariant rho J := by
        intro s x hx
        exact ⟨hV s x hx.1,m35_invariant_orthogonal rho hU F hF.2.1 s x hx.2⟩
      obtain ⟨S,hS,horth,hsup⟩ := ih (finrank ℂ J)
        (by rw [←hDim]; exact m35_residual_rank_drop V F hFV hF.1) J hJ rfl
      have hle (L : Submodule ℂ W) (hL : L∈S) : L≤J := by
        rw [←hsup]; exact le_iSup_of_le L (le_iSup_of_le hL le_rfl)
      refine ⟨insert F S,?_,?_,?_⟩
      · intro L hL
        rcases Finset.mem_insert.mp hL with rfl|hL
        · exact hF
        · exact hS L hL
      · intro L hL K hK hne
        rcases Finset.mem_insert.mp hL with hLF | hLS
        · rcases Finset.mem_insert.mp hK with hKF | hKS
          · exact (hne (hLF.trans hKF.symm)).elim
          · subst L
            exact (Submodule.le_orthogonal_orthogonal _).trans
              (Submodule.orthogonal_le ((hle K hKS).trans inf_le_right))
        · rcases Finset.mem_insert.mp hK with hKF | hKS
          · subst K
            exact (hle L hLS).trans inf_le_right
          · exact horth L hLS K hKS hne
      · rw [Finset.iSup_insert,hsup]
        exact m35_orthogonal_residual V F hFV

/-- A commuting operator makes its actual eigenspaces invariant.
Apply the preceding splitting within each spectral eigenspace. -/
theorem m35_eigenspace_invariant (rho : G →* End ℂ W) (A : End ℂ W)
    (hcomm : ∀ s, A*rho s=rho s*A) (a : ℂ) :
    M35Invariant rho (A.eigenspace a) := by
  intro s x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have h := congrArg (fun L : End ℂ W => L x) (hcomm s)
  simpa only [Module.End.mul_apply,hx,map_smul] using h

end Zeta23Arithmetic.Research.Step4Compression.Continuation
