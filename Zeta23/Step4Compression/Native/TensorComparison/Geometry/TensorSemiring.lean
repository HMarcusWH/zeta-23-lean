import Zeta23.Step4Compression.Native.TensorComparison.Geometry.TensorLaws

/-!
# The tensor semiring at a fixed finite set of grouped sites

Representatives are actual finite based arrays. The equivalence relation
is mutual restriction by actual local matrices. Every semiring operation
and law is constructed from the preceding array congruences and explicit
basis equivalences; no semiring or spectral law package is assumed.
-/

noncomputable section

namespace Zeta23.Step4Compression.Native.TensorComparison.Geometry

universe r u v

/-- A finite based array with its basis alphabets retained as data. -/
structure FiniteTensor (R : Type r) (S : Type u) where
  Alphabet : S → Type v
  finiteAlphabet : ∀ s, Fintype (Alphabet s)
  coeff : BasedTensor R Alphabet

attribute [instance] FiniteTensor.finiteAlphabet

variable {R : Type r} {S : Type u} [CommSemiring R] [Fintype S]

namespace FiniteTensor

def Res (x y : FiniteTensor.{r,u,v} R S) : Prop := Restricts x.coeff y.coeff

theorem Res.refl (x : FiniteTensor.{r,u,v} R S) : x.Res x := Restricts.refl _

theorem Res.trans {x y z : FiniteTensor.{r,u,v} R S}
    (hxy : x.Res y) (hyz : y.Res z) : x.Res z := Restricts.trans hxy hyz

def zero : FiniteTensor.{r,u,v} R S where
  Alphabet _ := PEmpty
  finiteAlphabet _ := inferInstance
  coeff := tensorZero

def one : FiniteTensor.{r,u,v} R S where
  Alphabet _ := PUnit
  finiteAlphabet _ := inferInstance
  coeff := tensorUnit

def add (x y : FiniteTensor.{r,u,v} R S) : FiniteTensor.{r,u,v} R S where
  Alphabet s := x.Alphabet s ⊕ y.Alphabet s
  finiteAlphabet _ := inferInstance
  coeff := directSum x.coeff y.coeff

def mul (x y : FiniteTensor.{r,u,v} R S) : FiniteTensor.{r,u,v} R S where
  Alphabet s := x.Alphabet s × y.Alphabet s
  finiteAlphabet _ := inferInstance
  coeff := tensor x.coeff y.coeff

theorem Res.add {x x' y y' : FiniteTensor.{r,u,v} R S}
    (hx : x.Res x') (hy : y.Res y') : (add x y).Res (add x' y') :=
  Restricts.directSum hx hy

theorem Res.mul {x x' y y' : FiniteTensor.{r,u,v} R S}
    (hx : x.Res x') (hy : y.Res y') : (mul x y).Res (mul x' y') :=
  Restricts.tensor hx hy

theorem mutual_of_reindex {x y : FiniteTensor.{r,u,v} R S}
    (e : ∀ s, x.Alphabet s ≃ y.Alphabet s) (h : reindex e x.coeff = y.coeff) :
    x.Res y ∧ y.Res x := by
  constructor
  · exact ⟨localReindex e, (restrict_reindex e x.coeff).trans h⟩
  · refine ⟨localReindex (fun s => (e s).symm), ?_⟩
    rw [restrict_reindex, ← h, reindex_symm]

end FiniteTensor

def tensorSetoid : Setoid (FiniteTensor.{r,u,v} R S) where
  r x y := x.Res y ∧ y.Res x
  iseqv := ⟨fun x => ⟨.refl x, .refl x⟩, And.symm,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

/-- Actual finite based tensors modulo mutual local-matrix restriction. -/
def TensorClass (R : Type r) (S : Type u) [CommSemiring R] [Fintype S] :=
  Quotient (tensorSetoid.{r,u,v} (R := R) (S := S))

def tensorClass (x : FiniteTensor.{r,u,v} R S) : TensorClass.{r,u,v} R S :=
  Quotient.mk _ x

theorem tensorClass_eq_iff (x y : FiniteTensor.{r,u,v} R S) :
    tensorClass x = tensorClass y ↔ x.Res y ∧ y.Res x := Quotient.eq

theorem tensorClass_eq_of_reindex {x y : FiniteTensor.{r,u,v} R S}
    (e : ∀ s, x.Alphabet s ≃ y.Alphabet s) (h : reindex e x.coeff = y.coeff) :
    tensorClass x = tensorClass y := Quotient.sound (FiniteTensor.mutual_of_reindex e h)

namespace TensorClass

instance : Zero (TensorClass.{r,u,v} R S) := ⟨tensorClass FiniteTensor.zero⟩
instance : One (TensorClass.{r,u,v} R S) := ⟨tensorClass FiniteTensor.one⟩

instance : Add (TensorClass.{r,u,v} R S) :=
  ⟨Quotient.map₂ FiniteTensor.add (fun _ _ h _ _ h' =>
    ⟨h.1.add h'.1, h.2.add h'.2⟩)⟩

instance : Mul (TensorClass.{r,u,v} R S) :=
  ⟨Quotient.map₂ FiniteTensor.mul (fun _ _ h _ _ h' =>
    ⟨h.1.mul h'.1, h.2.mul h'.2⟩)⟩

end TensorClass

theorem tensorClass_zero :
    tensorClass (FiniteTensor.zero : FiniteTensor.{r,u,v} R S) = 0 := rfl

theorem tensorClass_one :
    tensorClass (FiniteTensor.one : FiniteTensor.{r,u,v} R S) = 1 := rfl

theorem tensorClass_add (x y : FiniteTensor.{r,u,v} R S) :
    tensorClass (FiniteTensor.add x y) = tensorClass x + tensorClass y := rfl

theorem tensorClass_mul (x y : FiniteTensor.{r,u,v} R S) :
    tensorClass (FiniteTensor.mul x y) = tensorClass x * tensorClass y := rfl

/-- The actual quotient semiring, constructed from finite-array proofs. -/
instance placed_tensor_semiring : CommSemiring (TensorClass.{r,u,v} R S) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  nsmul := nsmulRec
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z
    exact tensorClass_eq_of_reindex
      (fun s => Equiv.sumAssoc (x.Alphabet s) (y.Alphabet s) (z.Alphabet s))
      (directSum_assoc x.coeff y.coeff z.coeff)
  zero_add a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact tensorClass_eq_of_reindex (fun s => Equiv.emptySum PEmpty (x.Alphabet s))
      (zero_directSum_reindex x.coeff)
  add_zero a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact tensorClass_eq_of_reindex (fun s => Equiv.sumEmpty (x.Alphabet s) PEmpty)
      (directSum_zero_reindex x.coeff)
  add_comm a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro x y
    exact tensorClass_eq_of_reindex (fun s => Equiv.sumComm (x.Alphabet s) (y.Alphabet s))
      (directSum_comm x.coeff y.coeff)
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z
    exact tensorClass_eq_of_reindex
      (fun s => Equiv.prodAssoc (x.Alphabet s) (y.Alphabet s) (z.Alphabet s))
      (tensor_assoc x.coeff y.coeff z.coeff)
  one_mul a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact tensorClass_eq_of_reindex (fun s => Equiv.punitProd (x.Alphabet s))
      (one_tensor_reindex x.coeff)
  mul_one a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact tensorClass_eq_of_reindex (fun s => Equiv.prodPUnit (x.Alphabet s))
      (tensor_one_reindex x.coeff)
  zero_mul a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact tensorClass_eq_of_reindex (fun s => Equiv.pemptyProd (x.Alphabet s))
      (zero_tensor_reindex x.coeff)
  mul_zero a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact tensorClass_eq_of_reindex (fun s => Equiv.prodPEmpty (x.Alphabet s))
      (tensor_zero_reindex x.coeff)
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z
    exact tensorClass_eq_of_reindex
      (fun s => Equiv.prodSumDistrib (x.Alphabet s) (y.Alphabet s) (z.Alphabet s))
      (tensor_directSum_left x.coeff y.coeff z.coeff)
  right_distrib a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z
    exact tensorClass_eq_of_reindex
      (fun s => Equiv.sumProdDistrib (x.Alphabet s) (y.Alphabet s) (z.Alphabet s))
      (tensor_directSum_right x.coeff y.coeff z.coeff)
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro x y
    exact tensorClass_eq_of_reindex (fun s => Equiv.prodComm (x.Alphabet s) (y.Alphabet s))
      (tensor_comm x.coeff y.coeff)

namespace FiniteTensor

/-- Restricting the zero array can produce exactly the zero arrays. -/
theorem zero_res_iff (x : FiniteTensor.{r,u,v} R S) :
    (zero : FiniteTensor.{r,u,v} R S).Res x ↔ x.coeff = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have hz : restrict f (zero : FiniteTensor.{r,u,v} R S).coeff = 0 := restrict_zero f
    exact hf.symm.trans hz
  · intro hx
    refine ⟨fun _ _ _ => 0, ?_⟩
    exact (restrict_zero (A := (zero : FiniteTensor.{r,u,v} R S).Alphabet) _).trans hx.symm

/-- At a nonempty support, deleting every basis coordinate gives the zero tensor. -/
theorem Res.to_zero [Nonempty S] (x : FiniteTensor.{r,u,v} R S) : x.Res zero := by
  refine ⟨fun _ _ _ => 0, ?_⟩
  funext y
  exact PEmpty.elim (y (Classical.choice ‹Nonempty S›))

end FiniteTensor

/-- Quotient zero is precisely literal zero of the coefficient array. -/
theorem tensorClass_eq_zero_iff [Nonempty S] (x : FiniteTensor.{r,u,v} R S) :
    tensorClass x = 0 ↔ x.coeff = 0 := by
  rw [← tensorClass_zero, tensorClass_eq_iff]
  exact ⟨fun h => (FiniteTensor.zero_res_iff x).mp h.2,
    fun h => ⟨FiniteTensor.Res.to_zero x, (FiniteTensor.zero_res_iff x).mpr h⟩⟩

/-- The concrete quotient does not identify zero and unit over a nontrivial base. -/
theorem tensorClass_zero_ne_one [Nontrivial R] : (0 : TensorClass.{r,u,v} R S) ≠ 1 := by
  intro h
  have hz : (FiniteTensor.zero : FiniteTensor.{r,u,v} R S).Res FiniteTensor.one :=
    ((tensorClass_eq_iff _ _).mp h).1
  have hc := (FiniteTensor.zero_res_iff (FiniteTensor.one : FiniteTensor.{r,u,v} R S)).mp hz
  have he := congrFun hc (fun _ => PUnit.unit)
  exact one_ne_zero he

end Zeta23.Step4Compression.Native.TensorComparison.Geometry
