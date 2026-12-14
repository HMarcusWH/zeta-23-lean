import Zeta23.Step4Compression.Native.TensorComparison.Geometry.PlacedTensor
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# Actual restriction congruences for tensor operations

The witnesses are concrete local matrices. Alphabet pushforward sums
coefficients along fibers and is kept distinct from changing the
coefficient ring. Tensor product and direct sum preserve restriction.
-/

open scoped BigOperators

namespace Zeta23.Step4Compression.Native.TensorComparison.Geometry

universe u v r

variable {R : Type r} {S : Type u} {A B C D : S → Type v}

def productAssignmentEquiv (A B : S → Type v) :
    (∀ s, A s × B s) ≃ ((∀ s, A s) × (∀ s, B s)) where
  toFun x := (fun s => (x s).1, fun s => (x s).2)
  invFun x := fun s => (x.1 s, x.2 s)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
variable [∀ s, Fintype (C s)] [∀ s, Fintype (D s)] [CommSemiring R]

/-- Matrix entries for the product of two local maps. -/
def localTensor (f : LocalMaps R A B) (g : LocalMaps R C D) :
    LocalMaps R (fun s => A s × C s) (fun s => B s × D s) :=
  fun s y x => f s y.1 x.1 * g s y.2 x.2

theorem restrict_tensor (f : LocalMaps R A B) (g : LocalMaps R C D)
    (t : BasedTensor R A) (u : BasedTensor R C) :
    restrict (localTensor f g) (tensor t u) = tensor (restrict f t) (restrict g u) := by
  classical
  funext y
  simp only [restrict, tensor, localTensor]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (productAssignmentEquiv A C)
  intro x
  rw [Finset.prod_mul_distrib]
  dsimp [productAssignmentEquiv]
  ac_rfl

theorem Restricts.tensor {t : BasedTensor R A} {t' : BasedTensor R B}
    {u : BasedTensor R C} {u' : BasedTensor R D}
    (ht : Restricts t t') (hu : Restricts u u') :
    Restricts (tensor t u) (tensor t' u') := by
  obtain ⟨f, hf⟩ := ht
  obtain ⟨g, hg⟩ := hu
  refine ⟨localTensor f g, ?_⟩
  rw [restrict_tensor, hf, hg]

/-- Permutation matrices implementing basis reindexing. -/
noncomputable def localReindex (e : ∀ s, A s ≃ B s) : LocalMaps R A B := by
  classical
  exact fun s b a => if e s a = b then 1 else 0

theorem restrict_reindex (e : ∀ s, A s ≃ B s) (t : BasedTensor R A) :
    restrict (localReindex e) t = reindex e t := by
  classical
  funext y
  have h (x : ∀ s, A s) : (∀ s, e s (x s) = y s) ↔
      x = (fun s => (e s).symm (y s)) := by
    constructor
    · intro hx
      funext s
      have he := congrArg (e s).symm (hx s)
      simpa using he
    · rintro rfl
      simp
  simp only [restrict, localReindex, reindex, Finset.prod_boole,
    Finset.mem_univ, forall_const, h, mul_ite, mul_one, mul_zero]
  simp

theorem Restricts.reindex (e : ∀ s, A s ≃ B s) (t : BasedTensor R A) :
    Restricts t (reindex e t) := ⟨localReindex e, restrict_reindex e t⟩

/-- The array obtained by pushing basis alphabets along arbitrary functions. -/
noncomputable def pushforward (e : ∀ s, A s → B s) (t : BasedTensor R A) :
    BasedTensor R B := by
  classical
  exact fun y => ∑ x, if (fun s => e s (x s)) = y then t x else 0

theorem pushforward_apply_injective (e : ∀ s, A s → B s)
    (he : ∀ s, Function.Injective (e s)) (t : BasedTensor R A) (x : ∀ s, A s) :
    pushforward e t (fun s => e s (x s)) = t x := by
  classical
  have h (z : ∀ s, A s) : (fun s => e s (z s)) = (fun s => e s (x s)) ↔ z = x := by
    constructor
    · intro hz
      exact funext fun s => he s (congrFun hz s)
    · rintro rfl
      rfl
  simp [pushforward, h]

theorem pushforward_eq_zero (e : ∀ s, A s → B s) (t : BasedTensor R A)
    (y : ∀ s, B s) (hy : ∀ x : ∀ s, A s, (fun s => e s (x s)) ≠ y) :
    pushforward e t y = 0 := by
  classical
  simp [pushforward, hy]

theorem restrict_pushforward (e : ∀ s, A s → B s)
    (f : LocalMaps R B C) (t : BasedTensor R A) :
    restrict f (pushforward e t) = restrict (fun s y x => f s y (e s x)) t := by
  classical
  funext y
  simp only [restrict, pushforward, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp [ite_mul]

theorem directSum_eq_pushforward (t : BasedTensor R A) (u : BasedTensor R C) :
    directSum t u = pushforward (fun _ => Sum.inl) t + pushforward (fun _ => Sum.inr) u := by
  classical
  funext x
  simp only [directSum, pushforward, Pi.add_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    split_ifs <;> rfl
  · apply Finset.sum_congr rfl
    intro c hc
    split_ifs <;> rfl

/-- Block diagonal local matrices on disjoint alphabets. -/
def localDirectSum (f : LocalMaps R A B) (g : LocalMaps R C D) :
    LocalMaps R (fun s => A s ⊕ C s) (fun s => B s ⊕ D s) :=
  fun s y x => match y, x with
    | .inl b, .inl a => f s b a
    | .inr d, .inr c => g s d c
    | _, _ => 0

private theorem restrict_left_block (f : LocalMaps R A B) (t : BasedTensor R A) :
    restrict (fun s (y : B s ⊕ D s) a => y.elim (fun b => f s b a) (fun _ => 0)) t =
      pushforward (fun _ => Sum.inl) (restrict f t) := by
  classical
  funext y
  by_cases hy : ∀ s, ∃ b : B s, y s = Sum.inl b
  · choose b hb using hy
    have he : y = fun s => Sum.inl (b s) := funext hb
    subst y
    rw [pushforward_apply_injective (fun s => (Sum.inl : B s → B s ⊕ D s))
      (fun _ => Sum.inl_injective)]
    rfl
  · obtain ⟨s, hs⟩ := not_forall.mp hy
    have hprod (x : ∀ s, A s) :
        (∏ i, (y i).elim (fun b => f i b (x i)) (fun _ => 0)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      cases hys : y s with
      | inl b => exact (hs ⟨b, hys⟩).elim
      | inr d => rfl
    have hout : ∀ b : ∀ s, B s, (fun s => Sum.inl (b s)) ≠ y := by
      intro b he
      exact hs ⟨b s, (congrFun he s).symm⟩
    rw [pushforward_eq_zero _ _ y hout]
    simp [restrict, hprod]

private theorem restrict_right_block (g : LocalMaps R C D) (u : BasedTensor R C) :
    restrict (fun s (y : B s ⊕ D s) c => y.elim (fun _ => 0) (fun d => g s d c)) u =
      pushforward (fun _ => Sum.inr) (restrict g u) := by
  classical
  funext y
  by_cases hy : ∀ s, ∃ d : D s, y s = Sum.inr d
  · choose d hd using hy
    have he : y = fun s => Sum.inr (d s) := funext hd
    subst y
    rw [pushforward_apply_injective (fun s => (Sum.inr : D s → B s ⊕ D s))
      (fun _ => Sum.inr_injective)]
    rfl
  · obtain ⟨s, hs⟩ := not_forall.mp hy
    have hprod (x : ∀ s, C s) :
        (∏ i, (y i).elim (fun _ => 0) (fun d => g i d (x i))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      cases hys : y s with
      | inl b => rfl
      | inr d => exact (hs ⟨d, hys⟩).elim
    have hout : ∀ d : ∀ s, D s, (fun s => Sum.inr (d s)) ≠ y := by
      intro d he
      exact hs ⟨d s, (congrFun he s).symm⟩
    rw [pushforward_eq_zero _ _ y hout]
    simp [restrict, hprod]

theorem restrict_directSum (f : LocalMaps R A B) (g : LocalMaps R C D)
    (t : BasedTensor R A) (u : BasedTensor R C) :
    restrict (localDirectSum f g) (directSum t u) =
      directSum (restrict f t) (restrict g u) := by
  rw [directSum_eq_pushforward, restrict_add, restrict_pushforward, restrict_pushforward,
    directSum_eq_pushforward]
  have hl : (fun s y a => localDirectSum f g s y (Sum.inl a)) =
      (fun s (y : B s ⊕ D s) a => y.elim (fun b => f s b a) (fun _ => 0)) := by
    funext s y a
    cases y <;> rfl
  have hr : (fun s y c => localDirectSum f g s y (Sum.inr c)) =
      (fun s (y : B s ⊕ D s) c => y.elim (fun _ => 0) (fun d => g s d c)) := by
    funext s y c
    cases y <;> rfl
  rw [hl, hr, restrict_left_block, restrict_right_block]

theorem Restricts.directSum {t : BasedTensor R A} {t' : BasedTensor R B}
    {u : BasedTensor R C} {u' : BasedTensor R D}
    (ht : Restricts t t') (hu : Restricts u u') :
    Restricts (directSum t u) (directSum t' u') := by
  obtain ⟨f, hf⟩ := ht
  obtain ⟨g, hg⟩ := hu
  refine ⟨localDirectSum f g, ?_⟩
  rw [restrict_directSum, hf, hg]

theorem Restricts.mapCoefficient {R' : Type*} [CommSemiring R'] (φ : R →+* R')
    {t : BasedTensor R A} {u : BasedTensor R B} (h : Restricts t u) :
    Restricts (mapCoefficient φ t) (mapCoefficient φ u) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun s b a => φ (f s b a), ?_⟩
  rw [← mapCoefficient_restrict, hf]

end Zeta23.Step4Compression.Native.TensorComparison.Geometry
