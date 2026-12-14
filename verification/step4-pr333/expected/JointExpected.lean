import Zeta23Arithmetic.Research.Step4Compression.S34.JointDefinitions

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters
open scoped Matrix ComplexOrder BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Step4PR333Expected.Joint

def S3401 : Prop :=
  ∀ (P : Parameters) (D : Data P) (μ r ε : ℝ),
    SourceCoverage D μ r ε → JointShortReceipt D r ε (Nat.ceil (log (1/ε)/μ))

def S3403 : Prop :=
  ∀ (P : Parameters) (D : Data P) (n k q : ℕ) (r ε δ K J : ℝ),
    0<n → n+k=D.rowDim → (D.rowDim:ℝ)-r-ε*D.rowDim≤n →
    δ≤q*finrank ℂ D.Column*D.budget →
    (r+ε*D.rowDim)*max (D.logB^2*D.budget+K-D.mainHeight-D.logB*D.budget) 0 +
      2*q*finrank ℂ D.Column*D.budget+J≤D.rowDim*(D.logB^2*D.budget-3*(D.logB*D.budget)) →
    (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+J+k*(K-D.mainHeight)≤
      n*(D.logB^2*D.budget)

def FullHeight : Prop :=
  ∀ (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n→D.rows)
    (V δ Q g : ℝ), FullQuotientCompletion D n k y V δ Q g →
      HeightReceipt D V δ (Q+k*g)

def S3409 : Prop :=
  ∀ (P : Parameters) (D : Data P), JointQuotientReceipt D → StarBound D

def S34C : Prop := JointQuotientSupplier → RiemannHypothesis

def S3C : Prop := (∀ (P : Parameters) (D : Data P), SourceSpectralCoverage D) → RiemannHypothesis

def ExactEnoughFromSpectral : Prop :=
  ∀ (P : Parameters) (D : Data P), SourceSpectralCoverage D → ExactEnough D

def S4QFullC : Prop := FullQuotientSupplier → RiemannHypothesis

def S34PlusFullC : Prop := FullAggregateSupplier → RiemannHypothesis

end Step4PR333Expected.Joint
