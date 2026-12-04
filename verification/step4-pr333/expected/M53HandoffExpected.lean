import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49TaggedReceiptData

/-! Statement fixtures for the four M53 handoff theorems. The tagged
receivers retain their supplied prefix. The last receiver retains its bound
on the actual presented period generators. -/
noncomputable section
open Real Module Parameters Data Space LevelPlaces.LevelForm
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M53Handoff

def FixedCompletion : Prop :=
  ∀ {P : Parameters} (D : Data P) (n : ℕ) (y : Fin n → D.rows) (V δ : ℝ),
    LinearIndependent ℂ y → n ≤ D.rowDim → D.IndexLe y δ →
    (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
    Nonempty (M49FixedCompletion D n y V δ)

def TaggedCompletion : Prop :=
  ∀ {P : Parameters} (D : Data P) (p : M48StrongPrefix D),
    Nonempty (M49FixedCompletion D p.w.basis.n p.w.basis.y
      (m49PrefixV D p) (m49PrefixDelta D p))

def TaggedRemainder : Prop :=
  ∀ {P : Parameters} (D : Data P), M48StrongPrefix D →
    D.m*D.remainder ≤ (23/2 : ℝ)*(D.logB*D.budget)

def LowerOfSharpGenerators : Prop :=
  ∀ {P : Parameters} (D : Data P) (n : ℕ) (y : Fin n → D.rows) (V δ : ℝ)
      (w : M49FixedCompletion D n y V δ),
    (∀ (i : Fin w.k) (σ : ℂ ≃+* ℂ) x,
      weylNormSq (σ ∘ (D.ι .one (w.generator i)).1 x) ≤ exp (3*D.x^200*D.b^2)) →
    (D.rowDim : ℝ)*(D.mainHeight-2*(D.logB*D.budget)) ≤
      V+2*δ+(w.k : ℝ)*(D.x^99+3*D.x^200*D.b^2+m49G D)

end Step4PR333Expected.M53Handoff
