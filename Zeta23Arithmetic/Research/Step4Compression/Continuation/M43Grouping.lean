import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43Intertwiners

/-! Partition by genuine linear intertwiner equivalence. Representatives
are from the actual finite family. Equal dimensions/eigenvalues are not
an equivalence criterion. Uncompiled continuation candidates. -/
noncomputable section
open Module Submodule Finset
open scoped InnerProductSpace BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {G W J : Type*} [Group G] [Fintype J] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
variable (F : J → Submodule ℂ W) (R : ∀ j,G →* End ℂ (F j))

/-- Equivalence of the actual restricted representations, irrespective
of the spectral eigenvalue attached to each copy. -/
def m43CopySetoid : Setoid J where
  r j k := M43Equivalent (R j) (R k)
  iseqv := by
    constructor
    · intro j
      exact ⟨LinearEquiv.refl ℂ (F j),fun _ _=>rfl⟩
    · rintro j k ⟨L,hL⟩
      refine ⟨L.symm,?_⟩
      intro g x
      apply L.injective
      simp only [LinearEquiv.apply_symm_apply,hL]
    · rintro j k l ⟨L,hL⟩ ⟨T,hT⟩
      refine ⟨L.trans T,?_⟩
      intro g x
      simp only [LinearEquiv.trans_apply,hL,hT]

/-- Surjectively enumerate actual equivalence classes and their fibers.
The indexing equivalence is explicit in both directions. -/
theorem m43_group_copies
    (hU : ∀ j g (x y : F j),⟪R j g x,R j g y⟫_ℂ=⟪x,y⟫_ℂ)
    (hI : ∀ j (K : Submodule ℂ (F j)),M35Invariant (R j) K → K=⊥ ∨ K=⊤)
    (hd : ∀ j,0<finrank ℂ (F j)) : Nonempty (M43Grouping F R) := by
  classical
  let S := m43CopySetoid F R
  let C := Quotient S
  let cls : J → C := Quotient.mk S
  have hsurj : Function.Surjective cls := by
    intro q
    exact Quotient.inductionOn q (fun j=>⟨j,rfl⟩)
  letI : Fintype C := Fintype.ofSurjective cls hsurj
  let r := Fintype.card C
  let enum : C ≃ Fin r := Fintype.equivFin C
  let tag (j : J) : Fin r := enum (cls j)
  have htag : Function.Surjective tag := enum.surjective.comp hsurj
  let rep (b : Fin r) : J := Classical.choose (htag b)
  have hrep (b : Fin r) : tag (rep b)=b := Classical.choose_spec (htag b)
  let fiber (b : Fin r) := {j : J // tag j=b}
  let m (b : Fin r) := Fintype.card (fiber b)
  let num (b : Fin r) : Fin (m b) ≃ fiber b := (Fintype.equivFin (fiber b)).symm
  let e : (Σ b : Fin r,fiber b) ≃ J :=
    { toFun := fun x=>x.2.1
      invFun := fun j=>⟨tag j,⟨j,rfl⟩⟩
      left_inv := by rintro ⟨b,j,hj⟩; subst b; rfl
      right_inv := fun _=>rfl }
  let copies : (Σ b : Fin r,Fin (m b)) ≃ J := (Equiv.sigmaCongrRight num).trans e
  have hc (b : Fin r) (i : Fin (m b)) : tag (copies ⟨b,i⟩)=b := (num b i).2
  have hm (b : Fin r) : 0<m b := by
    letI : Nonempty (fiber b) := ⟨⟨rep b,hrep b⟩⟩
    exact Fintype.card_pos
  have hE (b : Fin r) (i : Fin (m b)) : M43Equivalent (R (rep b)) (R (copies ⟨b,i⟩)) := by
    have H : cls (rep b)=cls (copies ⟨b,i⟩) := enum.injective ((hrep b).trans (hc b i).symm)
    exact Quotient.exact H
  have hiso (b : Fin r) (i : Fin (m b)) :=
    m43_unitary_intertwiner _ _ (hU (rep b)) (hU (copies ⟨b,i⟩)) (hI (rep b)) (hd (rep b)) (hE b i)
  choose U hU' using hiso
  refine ⟨⟨r,m,rep,copies,hm,U,hU',?_⟩⟩
  intro b c hbc h
  have H : cls (rep b)=cls (rep c) := Quotient.sound h
  exact hbc ((hrep b).symm.trans ((congrArg enum H).trans (hrep c)))

end Zeta23Arithmetic.Research.Step4Compression.Continuation
