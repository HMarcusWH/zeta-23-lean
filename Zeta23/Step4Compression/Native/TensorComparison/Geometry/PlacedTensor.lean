import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic

/-!
# Concrete finite based placed tensors

ERH §4.1 and the T01 specification use coefficients indexed by one finite
alphabet per grouped site. Alphabet types and coefficient types are
independent. The restrictions below are the literal finite sums of
products of entries of one matrix at each site. Grouping is an exact
equivalence of assignments; it does not identify coefficient entries.

These foundations do not assert the quotient tensor semiring or any
spectral comparison theorem. No external tensor law class is assumed.
-/

open scoped BigOperators

namespace Zeta23.Step4Compression.Native.TensorComparison.Geometry

universe u v w r

/-- Coefficients in a fixed finite based format. -/
abbrev BasedTensor (R : Type r) {S : Type u} (A : S → Type v) :=
  (∀ s, A s) → R

/-- A placement together with its actual coefficient array. -/
structure PlacedTensor (R : Type r) (V : Type w) {S : Type u}
    (A : S → Type v) where
  point : S → V
  coeff : BasedTensor R A

/-- Group all legs mapped to the same site, including empty fibers. -/
abbrev GroupedAlphabet {S : Type u} {T : Type w}
    (A : S → Type v) (g : S → T) (t : T) :=
  ∀ s : {s // g s = t}, A s.val

/-- The literal bijection between ungrouped and grouped assignments. -/
def groupingEquiv {S : Type u} {T : Type w} (A : S → Type v)
    (g : S → T) : (∀ s, A s) ≃ (∀ t, GroupedAlphabet A g t) :=
  Equiv.piCongrFiberwise (fun _ => Equiv.refl _)

@[simp] theorem groupingEquiv_apply {S : Type u} {T : Type w}
    (A : S → Type v) (g : S → T) (x : ∀ s, A s) (t : T)
    (s : {s // g s = t}) : groupingEquiv A g x t s = x s.val := rfl

@[simp] theorem groupingEquiv_symm_apply {S : Type u} {T : Type w}
    (A : S → Type v) (g : S → T) (x : ∀ t, GroupedAlphabet A g t) (s : S) :
    (groupingEquiv A g).symm x s = x (g s) ⟨s, rfl⟩ := rfl

/-- Grouping transports coefficients along an exact assignment equivalence. -/
def group {R : Type r} {S : Type u} {T : Type w} {A : S → Type v}
    (g : S → T) (t : BasedTensor R A) :
    BasedTensor R (GroupedAlphabet A g) :=
  fun x => t ((groupingEquiv A g).symm x)

@[simp] theorem group_apply_grouping {R : Type r} {S : Type u} {T : Type w}
    {A : S → Type v} (g : S → T) (t : BasedTensor R A) (x : ∀ s, A s) :
    group g t (groupingEquiv A g x) = t x := by simp [group]

section Arrays

variable {R : Type r} {R' : Type*} {S : Type u}
variable {A B C : S → Type v}

/-- Changing the coefficient ring leaves every basis alphabet intact. -/
def mapCoefficient (φ : R → R') (t : BasedTensor R A) : BasedTensor R' A :=
  fun x => φ (t x)

/-- Basis reindexing at each site. -/
def reindex (e : ∀ s, A s ≃ B s) (t : BasedTensor R A) : BasedTensor R B :=
  fun x => t (fun s => (e s).symm (x s))

@[simp] theorem reindex_refl (t : BasedTensor R A) :
    reindex (fun s => Equiv.refl (A s)) t = t := rfl

theorem reindex_trans (e : ∀ s, A s ≃ B s) (f : ∀ s, B s ≃ C s)
    (t : BasedTensor R A) :
    reindex f (reindex e t) = reindex (fun s => (e s).trans (f s)) t := rfl

@[simp] theorem reindex_symm (e : ∀ s, A s ≃ B s) (t : BasedTensor R A) :
    reindex (fun s => (e s).symm) (reindex e t) = t := by
  funext x
  simp [reindex]

/-- One actual finite matrix at each grouped site. -/
abbrev LocalMaps (R : Type r) (A B : S → Type v) :=
  ∀ s, B s → A s → R

variable [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
variable [∀ s, Fintype (C s)] [CommSemiring R]

/-- Apply all local matrices, including their full contraction sum. -/
noncomputable def restrict (f : LocalMaps R A B) (t : BasedTensor R A) :
    BasedTensor R B := by
  classical
  exact fun y => ∑ x, t x * ∏ s, f s (y s) (x s)

/-- The local identity matrices. -/
noncomputable def localId : LocalMaps R A A := by
  classical
  exact fun _ b a => if b = a then 1 else 0

/-- Matrix composition at each site; the intermediate alphabet is summed out. -/
def localComp (g : LocalMaps R B C) (f : LocalMaps R A B) : LocalMaps R A C :=
  fun s c a => ∑ b, f s b a * g s c b

theorem restrict_id (t : BasedTensor R A) : restrict localId t = t := by
  classical
  funext y
  simp only [restrict, localId, Finset.prod_boole, Finset.mem_univ, forall_const]
  have h (x : ∀ s, A s) : (∀ s, y s = x s) ↔ y = x :=
    ⟨fun h => funext h, fun h => congrFun h⟩
  simp only [h, mul_ite, mul_one, mul_zero]
  simp

theorem restrict_comp (f : LocalMaps R A B) (g : LocalMaps R B C)
    (t : BasedTensor R A) :
    restrict g (restrict f t) = restrict (localComp g f) t := by
  classical
  funext z
  simp only [restrict, localComp, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.prod_mul_distrib]
  exact mul_assoc _ _ _

theorem restrict_zero (f : LocalMaps R A B) : restrict f 0 = 0 := by
  funext y
  simp [restrict]

theorem restrict_add (f : LocalMaps R A B) (t u : BasedTensor R A) :
    restrict f (t + u) = restrict f t + restrict f u := by
  funext y
  simp [restrict, add_mul, Finset.sum_add_distrib]

theorem restrict_smul (f : LocalMaps R A B) (a : R) (t : BasedTensor R A) :
    restrict f (a • t) = a • restrict f t := by
  funext y
  simp [restrict, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem mapCoefficient_restrict [CommSemiring R'] (φ : R →+* R')
    (f : LocalMaps R A B) (t : BasedTensor R A) :
    mapCoefficient φ (restrict f t) =
      restrict (fun s b a => φ (f s b a)) (mapCoefficient φ t) := by
  funext y
  simp [mapCoefficient, restrict, map_sum, map_prod]

/-- An actual restriction relation, with the matrices as its witnesses. -/
def Restricts (t : BasedTensor R A) (u : BasedTensor R B) : Prop :=
  ∃ f : LocalMaps R A B, restrict f t = u

theorem Restricts.refl (t : BasedTensor R A) : Restricts t t :=
  ⟨localId, restrict_id t⟩

theorem Restricts.trans {t : BasedTensor R A} {u : BasedTensor R B}
    {v : BasedTensor R C} (htu : Restricts t u) (huv : Restricts u v) :
    Restricts t v := by
  obtain ⟨f, rfl⟩ := htu
  obtain ⟨g, hg⟩ := huv
  exact ⟨localComp g f, (restrict_comp f g t).symm.trans hg⟩

end Arrays

section Operations

variable {R : Type r} {R' : Type*} {S : Type u}
variable {A B C : S → Type v} [CommSemiring R]

/-- Tensor product with the two alphabets grouped at each site. -/
def tensor (t : BasedTensor R A) (u : BasedTensor R B) :
    BasedTensor R (fun s => A s × B s) :=
  fun x => t (fun s => (x s).1) * u (fun s => (x s).2)

theorem tensor_zero (t : BasedTensor R A) : tensor t (0 : BasedTensor R B) = 0 := by
  funext x
  simp [tensor]

theorem zero_tensor (u : BasedTensor R B) : tensor (0 : BasedTensor R A) u = 0 := by
  funext x
  simp [tensor]

theorem tensor_comm (t : BasedTensor R A) (u : BasedTensor R B) :
    reindex (fun s => Equiv.prodComm (A s) (B s)) (tensor t u) = tensor u t := by
  funext x
  exact mul_comm _ _

theorem tensor_assoc (t : BasedTensor R A) (u : BasedTensor R B)
    (v : BasedTensor R C) :
    reindex (fun s => Equiv.prodAssoc (A s) (B s) (C s)) (tensor (tensor t u) v) =
      tensor t (tensor u v) := by
  funext x
  exact mul_assoc _ _ _

/-- The scalar unit padded by a one-dimensional leg at every site. -/
def tensorUnit : BasedTensor R (fun _ : S => PUnit) := fun _ => 1

theorem tensor_unit (t : BasedTensor R A) (x : ∀ s, A s) :
    tensor t tensorUnit (fun s => (x s, PUnit.unit)) = t x := by
  simp [tensor, tensorUnit]

theorem unit_tensor (t : BasedTensor R A) (x : ∀ s, A s) :
    tensor tensorUnit t (fun s => (PUnit.unit, x s)) = t x := by
  simp [tensor, tensorUnit]

theorem mapCoefficient_tensor [CommSemiring R'] (φ : R →+* R')
    (t : BasedTensor R A) (u : BasedTensor R B) :
    mapCoefficient φ (tensor t u) =
      tensor (mapCoefficient φ t) (mapCoefficient φ u) := by
  funext x
  exact map_mul φ _ _

variable [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

/-- Direct sum on the specified support, using disjoint alphabets at every site. -/
noncomputable def directSum (t : BasedTensor R A) (u : BasedTensor R B) :
    BasedTensor R (fun s => A s ⊕ B s) := by
  classical
  exact fun x =>
    (∑ a, if (fun s => Sum.inl (a s)) = x then t a else 0) +
      ∑ b, if (fun s => Sum.inr (b s)) = x then u b else 0

theorem directSum_inl [Nonempty S] (t : BasedTensor R A)
    (u : BasedTensor R B) (a : ∀ s, A s) :
    directSum t u (fun s => Sum.inl (a s)) = t a := by
  classical
  have hinj (a' : ∀ s, A s) :
      (fun s => (Sum.inl (a' s) : A s ⊕ B s)) = (fun s => Sum.inl (a s)) ↔ a' = a := by
    constructor
    · intro h
      funext s
      exact Sum.inl.inj (congrFun h s)
    · rintro rfl
      rfl
  have hdis (b : ∀ s, B s) :
      (fun s => (Sum.inr (b s) : A s ⊕ B s)) ≠ (fun s => Sum.inl (a s)) := by
    intro h
    have h' := congrFun h (Classical.choice ‹Nonempty S›)
    cases h'
  simp [directSum, hinj, hdis]

theorem directSum_inr [Nonempty S] (t : BasedTensor R A)
    (u : BasedTensor R B) (b : ∀ s, B s) :
    directSum t u (fun s => Sum.inr (b s)) = u b := by
  classical
  have hinj (b' : ∀ s, B s) :
      (fun s => (Sum.inr (b' s) : A s ⊕ B s)) = (fun s => Sum.inr (b s)) ↔ b' = b := by
    constructor
    · intro h
      funext s
      exact Sum.inr.inj (congrFun h s)
    · rintro rfl
      rfl
  have hdis (a : ∀ s, A s) :
      (fun s => (Sum.inl (a s) : A s ⊕ B s)) ≠ (fun s => Sum.inr (b s)) := by
    intro h
    have h' := congrFun h (Classical.choice ‹Nonempty S›)
    cases h'
  simp [directSum, hinj, hdis]

theorem directSum_mixed (t : BasedTensor R A) (u : BasedTensor R B)
    (x : ∀ s, A s ⊕ B s)
    (hl : ∀ a : ∀ s, A s, (fun s => Sum.inl (a s)) ≠ x)
    (hr : ∀ b : ∀ s, B s, (fun s => Sum.inr (b s)) ≠ x) :
    directSum t u x = 0 := by
  classical
  simp [directSum, hl, hr]

theorem mapCoefficient_directSum [CommSemiring R'] (φ : R →+* R')
    (t : BasedTensor R A) (u : BasedTensor R B) :
    mapCoefficient φ (directSum t u) =
      directSum (mapCoefficient φ t) (mapCoefficient φ u) := by
  classical
  funext x
  simp [mapCoefficient, directSum, map_sum, apply_ite]

end Operations

section SharedLabels

variable {R : Type r} {R' : Type*} {S : Type u} {L : Type v}
variable [Fintype S] [Fintype L] [CommSemiring R]

/-- The literal diagonal sum of units, with unchanged label alphabet L. -/
noncomputable def sharedLabel : BasedTensor R (fun _ : S => L) := by
  classical
  exact fun x => ∑ j : L, if x = (fun _ => j) then 1 else 0

theorem sharedLabel_constant [Nonempty S] (j : L) :
    (sharedLabel (R := R) (S := S)) (fun _ => j) = 1 := by
  classical
  have h (i : L) : (fun _ : S => j) = (fun _ => i) ↔ j = i := by
    constructor
    · intro h
      exact congrFun h (Classical.choice ‹Nonempty S›)
    · intro h
      simp [h]
  simp [sharedLabel, h]

theorem sharedLabel_nonconstant (x : S → L)
    (hx : ∀ j, x ≠ (fun _ => j)) : (sharedLabel (R := R)) x = 0 := by
  classical
  simp [sharedLabel, hx]

theorem mapCoefficient_sharedLabel [CommSemiring R'] (φ : R →+* R') :
    mapCoefficient φ (sharedLabel (R := R) (S := S) (L := L)) =
      sharedLabel (R := R') (S := S) (L := L) := by
  classical
  funext x
  simp [mapCoefficient, sharedLabel, map_sum]

end SharedLabels

end Zeta23.Step4Compression.Native.TensorComparison.Geometry
