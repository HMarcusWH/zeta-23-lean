import Zeta23.Step4Compression.Native.TensorComparison.Geometry.TensorOperations

/-!
# Concrete tensor semiring laws before taking a quotient

All changes of format below are explicit bijections of basis alphabets.
The associated local permutation matrices have already been constructed.
-/

open scoped BigOperators

namespace Zeta23.Step4Compression.Native.TensorComparison.Geometry

universe u v r

variable {R : Type r} {S : Type u} {A B C D : S → Type v}
variable [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
variable [∀ s, Fintype (C s)] [∀ s, Fintype (D s)] [CommSemiring R]

/-- The local matrix for an arbitrary alphabet map, including a noninjective one. -/
noncomputable def localPushforward (e : ∀ s, A s → B s) : LocalMaps R A B := by
  classical
  exact fun s b a => if e s a = b then 1 else 0

theorem restrict_localPushforward (e : ∀ s, A s → B s) (t : BasedTensor R A) :
    restrict (localPushforward e) t = pushforward e t := by
  classical
  funext y
  have h (x : ∀ s, A s) : (∀ s, e s (x s) = y s) ↔ (fun s => e s (x s)) = y :=
    ⟨fun h => funext h, fun h => congrFun h⟩
  simp only [restrict, localPushforward, pushforward, Finset.prod_boole,
    Finset.mem_univ, forall_const, h, mul_ite, mul_one, mul_zero]

theorem Restricts.pushforward (e : ∀ s, A s → B s) (t : BasedTensor R A) :
    Restricts t (pushforward e t) := ⟨localPushforward e, restrict_localPushforward e t⟩

theorem pushforward_id (t : BasedTensor R A) : pushforward (fun _ x => x) t = t := by
  classical
  funext y
  simp [pushforward]

theorem pushforward_comp (e : ∀ s, A s → B s) (f : ∀ s, B s → C s)
    (t : BasedTensor R A) :
    pushforward f (pushforward e t) = pushforward (fun s => f s ∘ e s) t := by
  calc
    pushforward f (pushforward e t) =
        restrict (localPushforward f) (pushforward e t) :=
      (restrict_localPushforward f _).symm
    _ = restrict (fun s y x => localPushforward f s y (e s x)) t :=
      restrict_pushforward e _ t
    _ = pushforward (fun s => f s ∘ e s) t :=
      restrict_localPushforward (fun s => f s ∘ e s) t

theorem pushforward_zero (e : ∀ s, A s → B s) : pushforward e (0 : BasedTensor R A) = 0 := by
  classical
  funext y
  simp [pushforward]

theorem pushforward_add (e : ∀ s, A s → B s) (t u : BasedTensor R A) :
    pushforward e (t + u) = pushforward e t + pushforward e u := by
  classical
  funext y
  simp only [pushforward, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

theorem pushforward_equiv (e : ∀ s, A s ≃ B s) (t : BasedTensor R A) :
    pushforward (fun s => e s) t = reindex e t := by
  calc
    pushforward (fun s => e s) t = restrict (localPushforward (fun s => e s)) t :=
      (restrict_localPushforward _ _).symm
    _ = reindex e t := restrict_reindex e t

theorem reindex_zero (e : ∀ s, A s ≃ B s) : reindex e (0 : BasedTensor R A) = 0 := rfl

theorem reindex_add (e : ∀ s, A s ≃ B s) (t u : BasedTensor R A) :
    reindex e (t + u) = reindex e t + reindex e u := rfl

theorem reindex_pushforward (e : ∀ s, B s ≃ C s) (f : ∀ s, A s → B s)
    (t : BasedTensor R A) :
    reindex e (pushforward f t) = pushforward (fun s => e s ∘ f s) t := by
  rw [← pushforward_equiv, pushforward_comp]

theorem tensor_add_left (t u : BasedTensor R A) (v : BasedTensor R B) :
    tensor (t + u) v = tensor t v + tensor u v := by
  funext x
  simp [tensor, add_mul]

theorem tensor_add_right (t : BasedTensor R A) (u v : BasedTensor R B) :
    tensor t (u + v) = tensor t u + tensor t v := by
  funext x
  simp [tensor, mul_add]

theorem tensor_pushforward (e : ∀ s, A s → B s) (f : ∀ s, C s → D s)
    (t : BasedTensor R A) (u : BasedTensor R C) :
    tensor (pushforward e t) (pushforward f u) =
      pushforward (fun s x => (e s x.1, f s x.2)) (tensor t u) := by
  rw [← restrict_localPushforward e t, ← restrict_localPushforward f u,
    ← restrict_tensor, ← restrict_localPushforward]
  congr 1
  funext s y x
  rcases y with ⟨b, d⟩
  rcases x with ⟨a, c⟩
  simp only [localTensor, localPushforward, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem tensor_pushforward_left (e : ∀ s, A s → B s)
    (t : BasedTensor R A) (u : BasedTensor R C) :
    tensor (pushforward e t) u =
      pushforward (fun s x => (e s x.1, x.2)) (tensor t u) := by
  simpa only [pushforward_id] using tensor_pushforward e (fun _ x => x) t u

theorem tensor_pushforward_right (f : ∀ s, C s → D s)
    (t : BasedTensor R A) (u : BasedTensor R C) :
    tensor t (pushforward f u) =
      pushforward (fun s x => (x.1, f s x.2)) (tensor t u) := by
  simpa only [pushforward_id] using tensor_pushforward (fun _ x => x) f t u

theorem directSum_comm (t : BasedTensor R A) (u : BasedTensor R B) :
    reindex (fun s => Equiv.sumComm (A s) (B s)) (directSum t u) = directSum u t := by
  rw [directSum_eq_pushforward, reindex_add, reindex_pushforward, reindex_pushforward,
    directSum_eq_pushforward]
  exact add_comm _ _

theorem directSum_assoc (t : BasedTensor R A) (u : BasedTensor R B)
    (v : BasedTensor R C) :
    reindex (fun s => Equiv.sumAssoc (A s) (B s) (C s)) (directSum (directSum t u) v) =
      directSum t (directSum u v) := by
  simp only [directSum_eq_pushforward, reindex_add, reindex_pushforward,
    pushforward_add, pushforward_comp]
  exact add_assoc _ _ _

theorem tensor_directSum_right (t : BasedTensor R A) (u : BasedTensor R B)
    (v : BasedTensor R C) :
    reindex (fun s => Equiv.sumProdDistrib (A s) (B s) (C s))
      (tensor (directSum t u) v) = directSum (tensor t v) (tensor u v) := by
  rw [directSum_eq_pushforward, tensor_add_left, reindex_add,
    tensor_pushforward_left, tensor_pushforward_left,
    reindex_pushforward, reindex_pushforward, directSum_eq_pushforward]
  rfl

theorem tensor_directSum_left (t : BasedTensor R A) (u : BasedTensor R B)
    (v : BasedTensor R C) :
    reindex (fun s => Equiv.prodSumDistrib (A s) (B s) (C s))
      (tensor t (directSum u v)) = directSum (tensor t u) (tensor t v) := by
  rw [directSum_eq_pushforward, tensor_add_right, reindex_add,
    tensor_pushforward_right, tensor_pushforward_right,
    reindex_pushforward, reindex_pushforward, directSum_eq_pushforward]
  rfl

/-- The zero format has an empty basis alphabet at every site. -/
def tensorZero : BasedTensor R (fun _ : S => PEmpty.{v + 1}) := fun _ => 0

theorem directSum_zero_reindex (t : BasedTensor R A) :
    reindex (fun s => Equiv.sumEmpty (A s) PEmpty)
      (directSum t (tensorZero : BasedTensor R (fun _ : S => PEmpty.{v + 1}))) = t := by
  rw [directSum_eq_pushforward, reindex_add, reindex_pushforward]
  change pushforward (fun _ x => x) t + reindex _ (pushforward _ 0) = t
  rw [pushforward_id, pushforward_zero, reindex_zero, add_zero]

theorem zero_directSum_reindex (t : BasedTensor R A) :
    reindex (fun s => Equiv.emptySum PEmpty (A s))
      (directSum (tensorZero : BasedTensor R (fun _ : S => PEmpty.{v + 1})) t) = t := by
  rw [directSum_eq_pushforward, reindex_add, reindex_pushforward, reindex_pushforward]
  change pushforward _ (0 : BasedTensor R (fun _ : S => PEmpty.{v + 1})) +
    pushforward (fun _ x => x) t = t
  rw [pushforward_zero, pushforward_id, zero_add]

theorem tensor_one_reindex (t : BasedTensor R A) :
    reindex (fun s => Equiv.prodPUnit (A s))
      (tensor t (tensorUnit : BasedTensor R (fun _ : S => PUnit.{v + 1}))) = t := by
  funext x
  simp [reindex, tensor, tensorUnit, Equiv.prodPUnit]

theorem one_tensor_reindex (t : BasedTensor R A) :
    reindex (fun s => Equiv.punitProd (A s))
      (tensor (tensorUnit : BasedTensor R (fun _ : S => PUnit.{v + 1})) t) = t := by
  funext x
  simp [reindex, tensor, tensorUnit, Equiv.punitProd, Equiv.prodPUnit]

theorem tensor_zero_reindex (t : BasedTensor R A) :
    reindex (fun s => Equiv.prodPEmpty (A s))
      (tensor t (tensorZero : BasedTensor R (fun _ : S => PEmpty.{v + 1}))) = tensorZero := by
  change reindex _ (tensor t (0 : BasedTensor R (fun _ : S => PEmpty.{v + 1}))) = 0
  rw [tensor_zero, reindex_zero]

theorem zero_tensor_reindex (t : BasedTensor R A) :
    reindex (fun s => Equiv.pemptyProd (A s))
      (tensor (tensorZero : BasedTensor R (fun _ : S => PEmpty.{v + 1})) t) = tensorZero := by
  change reindex _ (tensor (0 : BasedTensor R (fun _ : S => PEmpty.{v + 1})) t) = 0
  rw [zero_tensor, reindex_zero]

end Zeta23.Step4Compression.Native.TensorComparison.Geometry
