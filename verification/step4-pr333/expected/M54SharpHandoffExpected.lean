import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData

/-! Statement-only fixtures for all five same-prefix sharp handoff receipts.
The sharp generator bound and price expressions are stated independently. -/
noncomputable section

open Real Module Space Data Parameters LevelPlaces.LevelForm
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace M54SharpHandoffExpected

def SharpGenerators {P : Parameters} {D : Data P} {n : ℕ}
    {rows : Fin n → D.rows} {volume loss : ℝ}
    (completion : M49FixedCompletion D n rows volume loss) : Prop :=
  ∀ (i : Fin completion.k) (σ : ℂ ≃+* ℂ) x,
    weylNormSq (σ ∘ (D.ι .one (completion.generator i)).1 x) ≤
      exp (3 * D.x ^ 200 * D.b ^ 2)

def FixedSharpCompletion : Prop :=
  ∀ {P : Parameters} (D : Data P) (n : ℕ) (rows : Fin n → D.rows) (volume loss : ℝ),
    LinearIndependent ℂ rows → n ≤ D.rowDim → D.IndexLe rows loss →
    (∀ σ : ℂ ≃+* ℂ, covolumeSq (D.Θ 1 ∘ rows) σ ≤ exp volume) →
    ∃ completion : M49FixedCompletion D n rows volume loss, SharpGenerators completion

def ComplementNorm : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {volume loss : ℝ}
    (completion : M49FixedCompletion D n rows volume loss),
    SharpGenerators completion →
    ∀ σ i, (D.Θ 1 (completion.z i)).normSqAt σ ≤ exp (D.x ^ 99 + 3 * D.x ^ 200 * D.b ^ 2)

def SharpQuotientReceipt : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {volume loss : ℝ}
    (completion : M49FixedCompletion D n rows volume loss),
    SharpGenerators completion →
    FullQuotientCompletion D n completion.k rows volume loss
      ((completion.k : ℝ) * (D.x ^ 99 + 3 * D.x ^ 200 * D.b ^ 2)) (m49G D)

def SharpPairedLower : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {volume loss : ℝ}
    (completion : M49FixedCompletion D n rows volume loss),
    SharpGenerators completion →
    (D.rowDim : ℝ) * (D.mainHeight - 2 * (D.logB * D.budget)) ≤
      volume + 2 * loss + (completion.k : ℝ) * (D.b ^ 2 *
        exp ((202 / 1000000000000 : ℝ) * D.logB))

def FixedNearquadratic : Prop :=
  ∀ {P : Parameters} (D : Data P) (n : ℕ) (rows : Fin n → D.rows) (volume loss : ℝ),
    LinearIndependent ℂ rows → n ≤ D.rowDim → D.IndexLe rows loss →
    (∀ σ : ℂ ≃+* ℂ, covolumeSq (D.Θ 1 ∘ rows) σ ≤ exp volume) →
    ∃ completion : M49FixedCompletion D n rows volume loss,
      SharpGenerators completion ∧
      FullQuotientCompletion D n completion.k rows volume loss
        ((completion.k : ℝ) * (D.x ^ 99 + 3 * D.x ^ 200 * D.b ^ 2)) (m49G D) ∧
      (D.rowDim : ℝ) * (D.mainHeight - 2 * (D.logB * D.budget)) ≤
        volume + 2 * loss + (completion.k : ℝ) * (D.b ^ 2 *
          exp ((202 / 1000000000000 : ℝ) * D.logB))

end M54SharpHandoffExpected
