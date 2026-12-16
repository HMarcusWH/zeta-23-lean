import Zeta23.Step4Compression.Native.TensorComparison.Geometry.TensorSemiring

/- Independent quotient contract: equality is precisely mutual actual local
   restriction, and the semiring instance is constructed on that quotient.
   No semiring law package is supplied as an input. This contract concerns a
   fixed finite set of grouped sites; it does not assert the geometric spectrum. -/

noncomputable section
open Zeta23.Step4Compression.Native.TensorComparison.Geometry

namespace Round8ContinuationTensorSemiringExpected

universe r u v
variable {R : Type r} {S : Type u} [CommSemiring R] [Fintype S]

example (x y : FiniteTensor.{r,u,v} R S) (s : S) :
    (FiniteTensor.add x y).Alphabet s = (x.Alphabet s ⊕ y.Alphabet s) := rfl
example (x y : FiniteTensor.{r,u,v} R S) (s : S) :
    (FiniteTensor.mul x y).Alphabet s = (x.Alphabet s × y.Alphabet s) := rfl
example (x y : FiniteTensor.{r,u,v} R S) :
    (FiniteTensor.add x y).coeff = directSum x.coeff y.coeff := rfl
example (x y : FiniteTensor.{r,u,v} R S) :
    (FiniteTensor.mul x y).coeff = tensor x.coeff y.coeff := rfl

def E_exact_quotient : Prop := ∀ x y : FiniteTensor.{r,u,v} R S,
  tensorClass x = tensorClass y ↔
    (∃ f : LocalMaps R x.Alphabet y.Alphabet, restrict f x.coeff = y.coeff) ∧
    (∃ g : LocalMaps R y.Alphabet x.Alphabet, restrict g y.coeff = x.coeff)
example : E_exact_quotient (R := R) (S := S) := tensorClass_eq_iff

def E_reindex : Prop := ∀ x y : FiniteTensor.{r,u,v} R S,
  ∀ e : ∀ s, x.Alphabet s ≃ y.Alphabet s,
  reindex e x.coeff = y.coeff → tensorClass x = tensorClass y
example : E_reindex (R := R) (S := S) := fun _ _ => tensorClass_eq_of_reindex

def E_zero : Prop := tensorClass (FiniteTensor.zero : FiniteTensor.{r,u,v} R S) = 0
example : E_zero (R := R) (S := S) := tensorClass_zero
def E_one : Prop := tensorClass (FiniteTensor.one : FiniteTensor.{r,u,v} R S) = 1
example : E_one (R := R) (S := S) := tensorClass_one

def E_add : Prop := ∀ x y : FiniteTensor.{r,u,v} R S,
  tensorClass (FiniteTensor.add x y) = tensorClass x + tensorClass y
example : E_add (R := R) (S := S) := tensorClass_add
def E_mul : Prop := ∀ x y : FiniteTensor.{r,u,v} R S,
  tensorClass (FiniteTensor.mul x y) = tensorClass x * tensorClass y
example : E_mul (R := R) (S := S) := tensorClass_mul

example : CommSemiring (TensorClass.{r,u,v} R S) := placed_tensor_semiring

def E_zero_restricts : Prop := ∀ x : FiniteTensor.{r,u,v} R S,
  FiniteTensor.zero.Res x ↔ x.coeff = 0
example : E_zero_restricts (R := R) (S := S) := FiniteTensor.zero_res_iff

def E_restricts_zero [Nonempty S] : Prop := ∀ x : FiniteTensor.{r,u,v} R S,
  x.Res FiniteTensor.zero
example [Nonempty S] : E_restricts_zero (R := R) (S := S) := FiniteTensor.Res.to_zero

def E_exact_zero [Nonempty S] : Prop := ∀ x : FiniteTensor.{r,u,v} R S,
  tensorClass x = 0 ↔ x.coeff = 0
example [Nonempty S] : E_exact_zero (R := R) (S := S) := tensorClass_eq_zero_iff

def E_noncollapse [Nontrivial R] : Prop := (0 : TensorClass.{r,u,v} R S) ≠ 1
example [Nontrivial R] : E_noncollapse (R := R) (S := S) := tensorClass_zero_ne_one

#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensorClass_eq_iff
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensorClass_eq_of_reindex
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensorClass_zero
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensorClass_one
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensorClass_add
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensorClass_mul
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.placed_tensor_semiring
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.FiniteTensor.zero_res_iff
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.FiniteTensor.Res.to_zero
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensorClass_eq_zero_iff
#print axioms Zeta23.Step4Compression.Native.TensorComparison.Geometry.tensorClass_zero_ne_one

end Round8ContinuationTensorSemiringExpected
