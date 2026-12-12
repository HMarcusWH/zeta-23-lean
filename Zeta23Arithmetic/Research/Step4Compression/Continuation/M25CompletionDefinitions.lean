import Zeta23Arithmetic.Research.Step4Compression.S34.DefectDefinitions

/-! M25 local intake. These are witness predicates, not theorem admissions.
A single selected family and a single FullQuotientCompletion carry every
rank, index, norm, determinant and height price into the aggregate. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34

/-- The actual M24 strong short-family statement. -/
def StrongShortFamily (D : Data P) : Prop :=
  ∃ (t : Finset D.G) (n : ℕ) (y : Fin n → D.rows),
    LinearIndependent ℂ y ∧ n=finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) ∧
    (∀ i,y i∈(⨆ s ∈ t,(D.projectedPoincare s).range)) ∧
    (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*Real.log D.b+finrank ℂ D.Column ∧
    (1-104/D.b^4)*D.rowDim≤n ∧
    D.IndexLe y (t.card*finrank ℂ D.Column*D.budget) ∧
    ∀ σ,covolumeSq (D.Θ 1 ∘ y) σ≤exp (n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget))

/-- Strong selected receipt retaining the literal t and y. The defect
receipt is derived from this quotient witness, not chosen separately. -/
def PaidStrongCompletion (D : Data P) : Prop :=
  ∃ (t : Finset D.G) (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
    0<n ∧ n+k=D.rowDim ∧ LinearIndependent ℂ y ∧
    n=finrank ℂ ↥(⨆ s ∈ t,(D.projectedPoincare s).range) ∧
    (∀ i,y i∈(⨆ s ∈ t,(D.projectedPoincare s).range)) ∧
    (t.card:ℝ)*finrank ℂ D.Column≤(80/19:ℝ)*D.rowDim*D.logB+finrank ℂ D.Column ∧
    (1-104/D.b^4)*D.rowDim≤n ∧
    δ=(t.card:ℝ)*finrank ℂ D.Column*D.budget ∧ D.IndexLe y δ ∧
    V=(n:ℝ)*(D.mainHeight-D.m*D.remainder+D.logB*D.budget) ∧
    FullQuotientCompletion D n k y V δ Q g ∧
    Q+(k:ℝ)*g≤(k:ℝ)*(D.b^3/4) ∧
    (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+k*(D.b^3/4-D.mainHeight)≤
      12*(n:ℝ)*(D.logB*D.budget) ∧
    (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+k*(D.b^3/4-D.mainHeight)≤
      n*(D.logB^2*D.budget)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
