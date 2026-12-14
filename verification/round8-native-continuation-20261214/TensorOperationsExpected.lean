import Zeta23.Step4Compression.Native.TensorComparison.Geometry.TensorOperations
import Zeta23.Step4Compression.Native.TensorComparison.Geometry.TensorLaws

/- Independent finite-array operation laws. All alphabets may be empty;
   restrictions are actual finite local matrices. Every commutation and
   distributivity equality explicitly carries its basis equivalence. -/

noncomputable section
open scoped BigOperators
open Zeta23.Step4Compression.Native.TensorComparison.Geometry

namespace Round8ContinuationTensorOperationsExpected
open Classical
universe u v r
variable {R : Type r} {S : Type u} {A B C D : S → Type v}
variable [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
variable [∀ s, Fintype (C s)] [∀ s, Fintype (D s)] [CommSemiring R]

example (f : LocalMaps R A B) (g : LocalMaps R C D) (s : S)
    (y : B s × D s) (x : A s × C s) :
    localTensor f g s y x = f s y.1 x.1 * g s y.2 x.2 := rfl

def E_tensor_restriction : Prop := ∀ (f : LocalMaps R A B) (g : LocalMaps R C D)
  (t : BasedTensor R A) (u : BasedTensor R C),
  restrict (localTensor f g) (tensor t u) = tensor (restrict f t) (restrict g u)
example : E_tensor_restriction (R := R) (A := A) (B := B) (C := C) (D := D) := restrict_tensor

def E_tensor_relation : Prop := ∀ (t : BasedTensor R A) (t' : BasedTensor R B)
  (u : BasedTensor R C) (u' : BasedTensor R D), Restricts t t' → Restricts u u' →
  Restricts (tensor t u) (tensor t' u')
example : E_tensor_relation (R := R) (A := A) (B := B) (C := C) (D := D) :=
  fun _ _ _ _ => Restricts.tensor

def E_reindex : Prop := ∀ (e : ∀ s, A s ≃ B s) (t : BasedTensor R A),
  restrict (localReindex e) t = reindex e t
example : E_reindex (R := R) (A := A) (B := B) := restrict_reindex

def E_pushforward : Prop := ∀ (e : ∀ s, A s → B s)
  (f : LocalMaps R B C) (t : BasedTensor R A),
  restrict f (pushforward e t) = restrict (fun s y x => f s y (e s x)) t
example : E_pushforward (R := R) (A := A) (B := B) (C := C) := restrict_pushforward

def E_sum_restriction : Prop := ∀ (f : LocalMaps R A B) (g : LocalMaps R C D)
  (t : BasedTensor R A) (u : BasedTensor R C),
  restrict (localDirectSum f g) (directSum t u) = directSum (restrict f t) (restrict g u)
example : E_sum_restriction (R := R) (A := A) (B := B) (C := C) (D := D) := restrict_directSum

def E_sum_relation : Prop := ∀ (t : BasedTensor R A) (t' : BasedTensor R B)
  (u : BasedTensor R C) (u' : BasedTensor R D), Restricts t t' → Restricts u u' →
  Restricts (directSum t u) (directSum t' u')
example : E_sum_relation (R := R) (A := A) (B := B) (C := C) (D := D) :=
  fun _ _ _ _ => Restricts.directSum

def E_coefficient_relation {R' : Type*} [CommSemiring R'] : Prop :=
  ∀ (φ : R →+* R') (t : BasedTensor R A) (u : BasedTensor R B), Restricts t u →
  Restricts (mapCoefficient φ t) (mapCoefficient φ u)
example {R' : Type*} [CommSemiring R'] :
    E_coefficient_relation (R := R) (R' := R') (A := A) (B := B) :=
  fun φ _ _ => Restricts.mapCoefficient φ

def E_actual_pushforward : Prop := ∀ (e : ∀ s, A s → B s) (t : BasedTensor R A),
  restrict (localPushforward e) t = pushforward e t
example : E_actual_pushforward (R := R) (A := A) (B := B) := restrict_localPushforward

def E_pushforward_comp : Prop := ∀ (e : ∀ s, A s → B s) (f : ∀ s, B s → C s)
  (t : BasedTensor R A), pushforward f (pushforward e t) = pushforward (fun s => f s ∘ e s) t
example : E_pushforward_comp (R := R) (A := A) (B := B) (C := C) := pushforward_comp

def E_tensor_pushforward : Prop := ∀ (e : ∀ s, A s → B s) (f : ∀ s, C s → D s)
  (t : BasedTensor R A) (u : BasedTensor R C),
  tensor (pushforward e t) (pushforward f u) =
    pushforward (fun s x => (e s x.1, f s x.2)) (tensor t u)
example : E_tensor_pushforward (R := R) (A := A) (B := B) (C := C) (D := D) := tensor_pushforward

def E_sum_comm : Prop := ∀ (t : BasedTensor R A) (u : BasedTensor R B),
  reindex (fun s => Equiv.sumComm (A s) (B s)) (directSum t u) = directSum u t
example : E_sum_comm (R := R) (A := A) (B := B) := directSum_comm

def E_sum_assoc : Prop := ∀ (t : BasedTensor R A) (u : BasedTensor R B) (v : BasedTensor R C),
  reindex (fun s => Equiv.sumAssoc (A s) (B s) (C s)) (directSum (directSum t u) v) =
    directSum t (directSum u v)
example : E_sum_assoc (R := R) (A := A) (B := B) (C := C) := directSum_assoc

def E_left_distrib : Prop := ∀ (t : BasedTensor R A) (u : BasedTensor R B) (v : BasedTensor R C),
  reindex (fun s => Equiv.prodSumDistrib (A s) (B s) (C s)) (tensor t (directSum u v)) =
    directSum (tensor t u) (tensor t v)
example : E_left_distrib (R := R) (A := A) (B := B) (C := C) := tensor_directSum_left

def E_right_distrib : Prop := ∀ (t : BasedTensor R A) (u : BasedTensor R B) (v : BasedTensor R C),
  reindex (fun s => Equiv.sumProdDistrib (A s) (B s) (C s)) (tensor (directSum t u) v) =
    directSum (tensor t v) (tensor u v)
example : E_right_distrib (R := R) (A := A) (B := B) (C := C) := tensor_directSum_right

def E_add_zero : Prop := ∀ t : BasedTensor R A,
  reindex (fun s => Equiv.sumEmpty (A s) PEmpty)
    (directSum t (tensorZero : BasedTensor R (fun _ : S => PEmpty.{v + 1}))) = t
example : E_add_zero (R := R) (A := A) := directSum_zero_reindex

def E_mul_one : Prop := ∀ t : BasedTensor R A,
  reindex (fun s => Equiv.prodPUnit (A s))
    (tensor t (tensorUnit : BasedTensor R (fun _ : S => PUnit.{v + 1}))) = t
example : E_mul_one (R := R) (A := A) := tensor_one_reindex

def E_mul_zero : Prop := ∀ t : BasedTensor R A,
  reindex (fun s => Equiv.prodPEmpty (A s))
    (tensor t (tensorZero : BasedTensor R (fun _ : S => PEmpty.{v + 1}))) = tensorZero
example : E_mul_zero (R := R) (A := A) := tensor_zero_reindex

end Round8ContinuationTensorOperationsExpected

#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.restrict_tensor
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.Restricts.tensor
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.restrict_reindex
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.restrict_pushforward
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.restrict_directSum
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.Restricts.directSum
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.Restricts.mapCoefficient
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.restrict_localPushforward
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.pushforward_comp
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensor_pushforward
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.directSum_comm
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.directSum_assoc
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensor_directSum_left
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensor_directSum_right
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.directSum_zero_reindex
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensor_one_reindex
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensor_zero_reindex
