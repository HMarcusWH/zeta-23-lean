import Zeta23Arithmetic.New.Endgame.LongForms
import Zeta23Arithmetic.New.Data.DataExist
import Zeta23Arithmetic.NativePrincipal

/-! Source-specific contracts. None of these definitions proves its premise.
The same actual D, family and volume comparison are retained throughout. -/
noncomputable section
open Finset Filter Real Module LinearMap Submodule LevelPlaces.LevelForm
open Parameters

namespace Zeta23Arithmetic.Research.Step4Compression.Common

def ExactEnough (D : Data P) : Prop :=
  0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
  ∃ t : Finset D.G, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1+D.b^2) ∧
    (1-4/D.b^2)*D.rowDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range)

def ExactShort (D : Data P) : Prop :=
  ∃ n, ∃ y : Fin n → D.rows, LinearIndependent ℂ y ∧
    (1-4/D.b^2)*D.rowDim ≤ n ∧
    (∃ δ ≤ 5*D.rowDim*log (1+D.b^2)*D.budget, D.IndexLe y δ) ∧
    ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
      exp (n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget))

def ExactLong (D : Data P) : Prop :=
  ∀ (n : ℕ) (y : Fin n → D.rows) (δ V : ℝ),
    LinearIndependent ℂ y → (1-4/D.b^2)*D.rowDim ≤ n →
    D.IndexLe y δ → (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) →
    D.rowDim*(D.mainHeight-3*(D.logB*D.budget)) ≤ V+2*δ

def StarBound (D : Data P) : Prop :=
  D.m*D.remainder ≤ D.logB^2*D.budget

def StarSupply : Prop := ∀ (P : Parameters) (D : Data P), StarBound D

def ParameterUpper : Prop :=
  ∀ (P : Parameters) (ε : ℝ), 0 < ε/6 → ε < 1/100 →
    ∀ᶠ x : ℝ in atTop, primeError P.d P.N₀ x ≤ x^(8*ε+(2:ℝ)⁻¹-1)

def SignedSelector : Prop :=
  ∀ (E E' : ℝ → ℝ) (r r' : ℂ → ℂ), IsPolar E r → IsPolar E' r' →
    ∀ᶠ t : ℝ in atTop, ∀ X ∈ Set.Icc 0 t.exp,
      ∃ u ∈ Set.Icc t (t^2), E u-X*E' u ≤ (-t).exp

def ExactCovolumeSupplier : Prop :=
  ∀ (P : Parameters) (D : Data P),
    0 < D.rowDim ∧ ExactShort D ∧ ExactLong D

/-- An actual uniform upper and lower height comparison for one family.
The forward height is exposed, not inferred from an arbitrary scalar budget.
No proof of integral completion or independent supply is asserted. -/
def HeightReceipt (D : Data P) (V δ price : ℝ) : Prop :=
  ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsFitFamily θ ∧
    D.𝔷 (1 : D.MFoldTwist) ≠ 0 ∧ (∀ ι, D.𝔷 (θ ι) ≠ 0) ∧
    HeightLe (2*D.rowDim*(2*(D.logB*D.budget)-D.mainHeight))
      (fun ι => D.𝔷 (1 : D.MFoldTwist)^2 / D.𝔷 (θ ι)^2) ∧
    HeightLe (V+2*δ+price) (fun ι => D.𝔷 (θ ι)/D.𝔷 (1 : D.MFoldTwist))

/-- The selected-family branch is distinct from the original exact long/short
types. The uniform covolume and integral-index certificates are actual source
predicates. The positive rank, both prices, and joint scalar budget use that
very family. A future supplier proof must authenticate the height certificate. -/
def AggregateReceipt (D : Data P) : Prop :=
  ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ J Q g : ℝ),
    0 < n ∧ n+k = D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) ∧
    V+2*δ ≤ n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget)+J ∧
    HeightReceipt D V δ (Q+k*g) ∧
    (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+J+Q+k*g-k*D.mainHeight ≤
      n*(D.logB^2*D.budget)

def AggregateSupplier : Prop :=
  ∀ (P : Parameters) (D : Data P), AggregateReceipt D

def DefectReceipt (D : Data P) : Prop :=
  ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ K J : ℝ),
    0 < n ∧ n+k = D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) ∧
    V ≤ n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget) ∧
    HeightReceipt D V δ (k*K+J) ∧
    (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+J+k*(K-D.mainHeight) ≤
      n*(D.logB^2*D.budget)

def DefectSupplier : Prop :=
  ∀ (P : Parameters) (D : Data P), DefectReceipt D

def QuotientReceipt (D : Data P) : Prop :=
  ∃ (n k : ℕ) (y : Fin n → D.rows) (V δ Q g : ℝ),
    0 < n ∧ n+k = D.rowDim ∧ LinearIndependent ℂ y ∧ D.IndexLe y δ ∧
    (∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) ∧
    V ≤ n*(D.mainHeight-D.m*D.remainder+D.logB*D.budget) ∧
    HeightReceipt D V δ (Q+k*g) ∧
    (2*(D.rowDim:ℝ)+n)*(D.logB*D.budget)+2*δ+Q+k*g-k*D.mainHeight ≤
      n*(D.logB^2*D.budget)

def QuotientSupplier : Prop :=
  ∀ (P : Parameters) (D : Data P), QuotientReceipt D

end Zeta23Arithmetic.Research.Step4Compression.Common
