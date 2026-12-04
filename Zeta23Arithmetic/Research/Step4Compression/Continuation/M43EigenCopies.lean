import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43EigenGroupingDefs
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! M43: eigenspace-first irreducible splitting, with an explicit decreasing
residual. No arithmetic inputs. Uncompiled continuation candidates. -/
noncomputable section
open Module Submodule Finset LinearMap
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {G W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- The nonzero invariant residual contains a genuine invariant eigencopy. -/
theorem m43_choose_eigencopy (rho : G →* End ℂ W) (A : End ℂ W)
    (hA : A.IsSymmetric) (hcomm : ∀ g, A * rho g = rho g * A)
    (V : Submodule ℂ W) (hV : M35Invariant rho V)
    (hAV : ∀ x∈V, A x∈V) (hne : V≠⊥) :
    ∃ (F : Submodule ℂ W) (t : ℝ), F≤V ∧ M35IrreducibleIn rho F ∧
      ∀ x∈F, A x=(t:ℂ) • x := by
  classical
  let T : End ℂ V := A.restrict hAV
  have hT : T.IsSymmetric := by
    intro x y
    change ⟪A (x:W),(y:W)⟫_ℂ=⟪(x:W),A (y:W)⟫_ℂ
    exact hA x y
  have hd : 0<finrank ℂ V := Nat.pos_of_ne_zero (fun h => hne (Submodule.finrank_eq_zero.mp h))
  let i : Fin (finrank ℂ V) := ⟨0,hd⟩
  let t := hT.eigenvalues rfl i
  let x := hT.eigenvectorBasis rfl i
  have hx : (x:W)≠0 := by
    intro hz
    have hz' : x=0 := Subtype.ext hz
    have hnorm := (hT.eigenvectorBasis rfl).orthonormal.1 i
    change ‖x‖=1 at hnorm
    simp [hz'] at hnorm
  have he : A (x:W)=(t:ℂ) • (x:W) := by
    exact congrArg Subtype.val (hT.apply_eigenvectorBasis rfl i)
  let K := V ⊓ A.eigenspace (t:ℂ)
  have hK : M35Invariant rho K := by
    intro g z hz
    exact ⟨hV g z hz.1,m35_eigenspace_invariant rho A hcomm _ g z hz.2⟩
  have hk : K≠⊥ := by
    intro hz
    have hm : (x:W)∈K := ⟨x.2,Module.End.mem_eigenspace_iff.mpr he⟩
    rw [hz,Submodule.mem_bot] at hm
    exact hx hm
  obtain ⟨F,hF,hI⟩ := m35_minimal_invariant rho K hK hk
  refine ⟨F,t,hF.trans inf_le_left,hI,?_⟩
  intro z hz
  exact Module.End.mem_eigenspace_iff.mp (hF hz).2

/-- The residual of a symmetric scalar eigencopy remains A-invariant. -/
theorem m43_residual_mean_invariant (A : End ℂ W) (hA : A.IsSymmetric)
    (V F : Submodule ℂ W) (hAV : ∀ x∈V,A x∈V) (t : ℝ)
    (hF : ∀ x∈F,A x=(t:ℂ) • x) :
    ∀ x∈V⊓Fᗮ,A x∈V⊓Fᗮ := by
  intro x hx
  refine ⟨hAV x hx.1,?_⟩
  intro y hy
  rw [←hA,hF y hy,inner_smul_left,hx.2 y hy,mul_zero]

/-- The finite list of subspaces is not indexed by distinct numerical
values. Each occurrence is a nonzero actual irreducible eigencopy. -/
theorem m43_split_eigencopies (rho : G →* End ℂ W)
    (hU : ∀ s x y,⟪rho s x,rho s y⟫_ℂ=⟪x,y⟫_ℂ)
    (A : End ℂ W) (hA : A.IsSymmetric) (hcomm : ∀ s,A*rho s=rho s*A)
    (V : Submodule ℂ W) (hV : M35Invariant rho V) (hAV : ∀ x∈V,A x∈V) :
    ∃ S : Finset (Submodule ℂ W),
      (∀ F∈S,M35IrreducibleIn rho F ∧ ∃ t : ℝ,∀ x∈F,A x=(t:ℂ) • x) ∧
      (∀ F∈S,∀ J∈S,F≠J → F≤Jᗮ) ∧ (⨆ F∈S,F)=V := by
  classical
  induction hDim : finrank ℂ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hz : V=⊥
    · exact ⟨∅,by simp [hz]⟩
    · obtain ⟨F,t,hFV,hF,ht⟩ := m43_choose_eigencopy rho A hA hcomm V hV hAV hz
      let J := V⊓Fᗮ
      have hJ : M35Invariant rho J := fun s x hx =>
        ⟨hV s x hx.1,m35_invariant_orthogonal rho hU F hF.2.1 s x hx.2⟩
      have hAJ := m43_residual_mean_invariant A hA V F hAV t ht
      obtain ⟨S,hS,horth,hsup⟩ := ih (finrank ℂ J)
        (by rw [←hDim]; exact m35_residual_rank_drop V F hFV hF.1) J hJ hAJ rfl
      have hle (L : Submodule ℂ W) (hL : L∈S) : L≤J := by
        rw [←hsup]; exact le_iSup_of_le L (le_iSup_of_le hL le_rfl)
      refine ⟨insert F S,?_,?_,?_⟩
      · intro L hL
        rcases Finset.mem_insert.mp hL with rfl|hL
        · exact ⟨hF,t,ht⟩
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

/-- Irreducibility of the ambient copy implies irreducibility of the
restricted action; no assumption on a coordinate matrix is needed. -/
theorem m43_restricted_irreducible (rho : G →* End ℂ W) (F : Submodule ℂ W)
    (hF : M35IrreducibleIn rho F) (J : Submodule ℂ F)
    (hJ : M35Invariant (m43Restrict rho F hF.2.1) J) : J=⊥ ∨ J=⊤ := by
  let K := J.map F.subtype
  have hKF : K≤F := by rintro x ⟨y,hy,rfl⟩; exact y.2
  have hK : M35Invariant rho K := by
    rintro g x ⟨y,hy,rfl⟩
    exact ⟨m43Restrict rho F hF.2.1 g y,hJ g y hy,rfl⟩
  have he : K.comap F.subtype=J := by
    simp [K,Submodule.comap_map_eq_of_injective F.subtype_injective]
  rcases hF.2.2 K hKF hK with h|h
  · left
    rw [←he,h,Submodule.comap_bot_of_injective F.subtype_injective]
  · right
    rw [←he,h]
    ext x; simp

end Zeta23Arithmetic.Research.Step4Compression.Continuation
