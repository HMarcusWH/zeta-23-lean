import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M22DefectCompletionCandidate

/-! Independent statement fixtures for the actual fixed-prefix and height receipts.
The archived period-generator span remains an explicit premise. The imports
provide the fixed witness interface without either new theorem module. -/
noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters Data Space LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S34
open Zeta23Arithmetic.Research.Step4Compression.Common

namespace M49FixedHeightExpected

def FixedCompletion : Prop :=
  ∀ {P : Parameters} (D : Data P) (n : ℕ) (rows : Fin n → D.rows) (V δ : ℝ),
    PeriodGeneratorSpan D → LinearIndependent ℂ rows → D.IndexLe rows δ →
    (∀ σ, covolumeSq (D.Θ 1 ∘ rows) σ ≤ exp V) →
    Nonempty (M49FixedCompletion D n rows V δ)

def ComplementNorm : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ),
    ∀ σ a, (D.Θ 1 (w.z a)).normSqAt σ ≤ exp (D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2)

def GammaNonzero : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ) (ι : PrimePadicIso),
    m49Gamma D w.period w.θ ι ≠ 0

def GammaHeight : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ),
    HeightLe (m49G D) (fun ι => (‖m49Gamma D w.period w.θ ι‖ ^ 2)⁻¹)

def ComplementIntegral : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ) (ι : PrimePadicIso)
    (j : ℂ →+* ℂ_[ι.1]) (a : Fin w.k),
    m49Gamma D w.period w.θ ι • D.Θ (w.θ ι) (w.z a) ∈ integralForms ⟨j⟩

def PairingIntegral : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ) (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]),
    ∀ x ∈ m49Lattice D w.θ ι (j.comp (starRingEnd ℂ)),
      ∀ v ∈ m49Lattice D w.θ ι j, ‖j ⟪x, v⟫_ℂ‖ ≤ 1

def Recombine : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ) (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]),
    ∃ coefficients : Matrix (Fin n ⊕ Fin w.k) (Fin n ⊕ Fin w.k) ℂ,
      exp (-w.e ι.1) * ‖j (m49Gamma D w.period w.θ ι)‖ ^ w.k ≤ ‖j coefficients.det‖ ∧
      ∀ i, ∑ l, coefficients i l • D.Θ (w.θ ι) ((rows ⊕ᵥ w.z) l) ∈ m49Lattice D w.θ ι j

def RecombinePair : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ) (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]),
    let conjugate := j.comp (starRingEnd ℂ)
    ∃ left right : Matrix (Fin n ⊕ Fin w.k) (Fin n ⊕ Fin w.k) ℂ,
      (∀ i, ∑ l, left i l • D.Θ (w.θ ι) ((rows ⊕ᵥ w.z) l) ∈ m49Lattice D w.θ ι conjugate) ∧
      (∀ i, ∑ l, right i l • D.Θ (w.θ ι) ((rows ⊕ᵥ w.z) l) ∈ m49Lattice D w.θ ι j) ∧
      exp (-2 * w.e ι.1) * ‖conjugate (m49Gamma D w.period w.θ ι)‖ ^ w.k *
        ‖j (m49Gamma D w.period w.θ ι)‖ ^ w.k ≤ ‖conjugate left.det‖ * ‖j right.det‖

def FullCovolume : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ),
    ∀ σ, covolumeSq (D.Θ 1 ∘ (rows ⊕ᵥ w.z)) σ ≤ exp (V + m49Q D w.k)

def PriceEighth : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ),
    m49Q D w.k + (w.k : ℝ) * m49G D ≤ (w.k : ℝ) * (D.b ^ 3 / 8)

def PriceQuarter : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ),
    m49Q D w.k + (w.k : ℝ) * m49G D ≤ (w.k : ℝ) * (D.b ^ 3 / 4)

def ThetaInjective : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ},
    M49FixedCompletion D n rows V δ → Function.Injective (D.Θ 1)

def VolumeNonzero : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ),
    D.𝔷 1 ≠ 0 ∧ ∀ ι : PrimePadicIso, D.𝔷 (w.θ ι) ≠ 0

def DefectReceipt : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ),
    FullDefectCompletion D n w.k rows V δ (D.b ^ 3 / 8) 0

def ForwardHeight : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ),
    HeightLe (V + 2 * δ + m49Q D w.k + (w.k : ℝ) * m49G D)
      (fun ι => D.𝔷 (w.θ ι) / D.𝔷 1)

def PairedLower : Prop :=
  ∀ {P : Parameters} {D : Data P} {n : ℕ} {rows : Fin n → D.rows} {V δ : ℝ}
    (w : M49FixedCompletion D n rows V δ),
    (D.rowDim : ℝ) * (D.mainHeight - 2 * (D.logB * D.budget)) ≤
      V + 2 * δ + m49Q D w.k + (w.k : ℝ) * m49G D

end M49FixedHeightExpected
