import Zeta23.Step4Compression.Native.TensorComparison.Geometry.PlacedTensor

/- Independent concrete-array contracts. Coefficients and basis alphabets
   remain distinct types, and restrictions sum over all actual assignments.
   No spectral/geometric law record supplies these identities. -/

noncomputable section
open scoped BigOperators
open Zeta23.Step4Compression.Native.TensorComparison.Geometry

namespace Round8ContinuationTensorArrayExpected
open Classical

universe u v w r
variable {R : Type r} {R' : Type*} {S : Type u} {T : Type w}
variable {A B C : S → Type v}

example : BasedTensor R A = ((∀ s, A s) → R) := rfl
example : LocalMaps R A B = (∀ s, B s → A s → R) := rfl
example (g : S → T) (x : ∀ s, A s) (t : T) (s : {s // g s = t}) :
    groupingEquiv A g x t s = x s.val := rfl

def E_group : Prop := ∀ (g : S → T) (t : BasedTensor R A) (x : ∀ s, A s),
  group g t (groupingEquiv A g x) = t x
example : E_group (R := R) (T := T) (A := A) := group_apply_grouping

def E_reindex : Prop := ∀ (e : ∀ s, A s ≃ B s) (f : ∀ s, B s ≃ C s)
  (t : BasedTensor R A),
  reindex f (reindex e t) = reindex (fun s => (e s).trans (f s)) t
example : E_reindex (R := R) (A := A) (B := B) (C := C) := reindex_trans

section Finite
variable [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
variable [∀ s, Fintype (C s)] [CommSemiring R]

example (f : LocalMaps R A B) (t : BasedTensor R A) (y : ∀ s, B s) :
    restrict f t y = ∑ x, t x * ∏ s, f s (y s) (x s) := rfl

def E_identity : Prop := ∀ t : BasedTensor R A, restrict localId t = t
example : E_identity (R := R) (A := A) := restrict_id

def E_composition : Prop := ∀ (f : LocalMaps R A B) (g : LocalMaps R B C)
  (t : BasedTensor R A), restrict g (restrict f t) = restrict (localComp g f) t
example : E_composition (R := R) (A := A) (B := B) (C := C) := restrict_comp

def E_add : Prop := ∀ (f : LocalMaps R A B) (t u : BasedTensor R A),
  restrict f (t + u) = restrict f t + restrict f u
example : E_add (R := R) (A := A) (B := B) := restrict_add

def E_preorder : Prop := ∀ (t : BasedTensor R A) (u : BasedTensor R B)
  (v : BasedTensor R C), Restricts t u → Restricts u v → Restricts t v
example : E_preorder (R := R) (A := A) (B := B) (C := C) := fun _ _ _ => Restricts.trans

def E_coefficient_restriction [CommSemiring R'] : Prop :=
  ∀ (φ : R →+* R') (f : LocalMaps R A B) (t : BasedTensor R A),
  mapCoefficient φ (restrict f t) =
    restrict (fun s b a => φ (f s b a)) (mapCoefficient φ t)
example [CommSemiring R'] : E_coefficient_restriction (R := R) (R' := R') (A := A) (B := B) :=
  mapCoefficient_restrict

def E_left_block [Nonempty S] : Prop := ∀ (t : BasedTensor R A)
  (u : BasedTensor R B) (a : ∀ s, A s), directSum t u (fun s => Sum.inl (a s)) = t a
example [Nonempty S] : E_left_block (R := R) (A := A) (B := B) := directSum_inl

def E_right_block [Nonempty S] : Prop := ∀ (t : BasedTensor R A)
  (u : BasedTensor R B) (b : ∀ s, B s), directSum t u (fun s => Sum.inr (b s)) = u b
example [Nonempty S] : E_right_block (R := R) (A := A) (B := B) := directSum_inr

def E_mixed : Prop := ∀ (t : BasedTensor R A) (u : BasedTensor R B) (x : ∀ s, A s ⊕ B s),
  (∀ a : ∀ s, A s, (fun s => Sum.inl (a s)) ≠ x) →
  (∀ b : ∀ s, B s, (fun s => Sum.inr (b s)) ≠ x) → directSum t u x = 0
example : E_mixed (R := R) (A := A) (B := B) := directSum_mixed

def E_coefficient_sum [CommSemiring R'] : Prop :=
  ∀ (φ : R →+* R') (t : BasedTensor R A) (u : BasedTensor R B),
  mapCoefficient φ (directSum t u) = directSum (mapCoefficient φ t) (mapCoefficient φ u)
example [CommSemiring R'] : E_coefficient_sum (R := R) (R' := R') (A := A) (B := B) :=
  mapCoefficient_directSum
end Finite

section Products
variable [CommSemiring R]
example (t : BasedTensor R A) (u : BasedTensor R B) (x : ∀ s, A s × B s) :
    tensor t u x = t (fun s => (x s).1) * u (fun s => (x s).2) := rfl

def E_comm : Prop := ∀ (t : BasedTensor R A) (u : BasedTensor R B),
  reindex (fun s => Equiv.prodComm (A s) (B s)) (tensor t u) = tensor u t
example : E_comm (R := R) (A := A) (B := B) := tensor_comm

def E_assoc : Prop := ∀ (t : BasedTensor R A) (u : BasedTensor R B) (v : BasedTensor R C),
  reindex (fun s => Equiv.prodAssoc (A s) (B s) (C s)) (tensor (tensor t u) v) =
    tensor t (tensor u v)
example : E_assoc (R := R) (A := A) (B := B) (C := C) := tensor_assoc

def E_coefficient_tensor [CommSemiring R'] : Prop :=
  ∀ (φ : R →+* R') (t : BasedTensor R A) (u : BasedTensor R B),
  mapCoefficient φ (tensor t u) = tensor (mapCoefficient φ t) (mapCoefficient φ u)
example [CommSemiring R'] : E_coefficient_tensor (R := R) (R' := R') (A := A) (B := B) :=
  mapCoefficient_tensor
end Products

section Labels
variable {L : Type v} [Fintype S] [Fintype L] [CommSemiring R]
def E_label_constant [Nonempty S] : Prop := ∀ j : L,
  sharedLabel (R := R) (S := S) (fun _ => j) = 1
example [Nonempty S] : E_label_constant (R := R) (S := S) (L := L) := sharedLabel_constant

def E_label_nonconstant : Prop := ∀ x : S → L,
  (∀ j, x ≠ (fun _ => j)) → sharedLabel (R := R) x = 0
example : E_label_nonconstant (R := R) (S := S) (L := L) := sharedLabel_nonconstant

def E_coefficient_labels [CommSemiring R'] : Prop := ∀ φ : R →+* R',
  mapCoefficient φ (sharedLabel (R := R) (S := S) (L := L)) =
    sharedLabel (R := R') (S := S) (L := L)
example [CommSemiring R'] : E_coefficient_labels (R := R) (R' := R') (S := S) (L := L) :=
  mapCoefficient_sharedLabel
end Labels

end Round8ContinuationTensorArrayExpected

#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.group_apply_grouping
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.reindex_trans
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.restrict_id
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.restrict_comp
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.restrict_add
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.Restricts.trans
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.mapCoefficient_restrict
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.directSum_inl
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.directSum_inr
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.directSum_mixed
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.mapCoefficient_directSum
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensor_comm
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensor_assoc
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.mapCoefficient_tensor
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.sharedLabel_constant
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.sharedLabel_nonconstant
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.mapCoefficient_sharedLabel
