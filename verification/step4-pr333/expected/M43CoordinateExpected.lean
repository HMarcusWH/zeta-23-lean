import Zeta23Arithmetic.Research.Step4Compression.Continuation.M43CoordinateDefs
import Zeta23Arithmetic.Research.Step4Compression.S3.IsotypicDefinitions

/-! Frozen finite coordinate statements for M43. All norms and inner
products on the carrier use its Hilbert structure. Coordinate matrices
supply the exact finite action, projection range and mask. -/

noncomputable section
open Module Submodule Matrix LinearMap
open scoped InnerProductSpace Matrix BigOperators

namespace Step4PR333Expected.M43Coordinate

open Zeta23Arithmetic.Research.Step4Compression.S3

abbrev Coords {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}
    (basis : OrthonormalBasis (Fin n) ℂ W) : W ≃ₗ[ℂ] (Fin n → ℂ) :=
  basis.toBasis.equivFun

abbrev MatrixOf {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}
    (basis : OrthonormalBasis (Fin n) ℂ W) (T : End ℂ W) : Matrix (Fin n) (Fin n) ℂ :=
  T.toMatrix basis.toBasis basis.toBasis

abbrev UnitaryAction {G W : Type*} [Group G] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (act : G →* End ℂ W) : Prop :=
  ∀ g x y, ⟪act g x, act g y⟫_ℂ = ⟪x, y⟫_ℂ

def CoordinateApply : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (x : W) (i : Fin n),
    Coords basis x i = ⟪basis i, x⟫_ℂ

def CoordinateInner : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (x y : W),
    (∑ i, star (Coords basis x i) * Coords basis y i) = ⟪x, y⟫_ℂ

def CoordinateNorm : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (x : W),
    ∑ i, ‖Coords basis x i‖ ^ 2 = ‖x‖ ^ 2

def MatrixEntry : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (T : End ℂ W) (i j : Fin n),
    MatrixOf basis T i j = ⟪basis i, T (basis j)⟫_ℂ

def MatrixAction : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (T : End ℂ W) (x : W),
    (MatrixOf basis T).mulVecLin (Coords basis x) = Coords basis (T x)

def MatrixProduct : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (S T : End ℂ W),
    MatrixOf basis (S * T) = MatrixOf basis S * MatrixOf basis T

def MatrixIdentity : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W), MatrixOf basis (1 : End ℂ W) = 1

def MatrixAdjoint : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (T : End ℂ W),
    (MatrixOf basis T)ᴴ = MatrixOf basis T.adjoint

def InverseAction : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {G : Type*} [Group G] (act : G →* End ℂ W) (g : G) (x : W), act g (act g⁻¹ x) = x

def AdjointAction : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {G : Type*} [Group G] (act : G →* End ℂ W), UnitaryAction act →
    ∀ g : G, (act g).adjoint = act g⁻¹

def MatrixUnitary : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) {G : Type*} [Group G] (act : G →* End ℂ W),
    UnitaryAction act → ∀ g : G,
      (MatrixOf basis (act g))ᴴ * MatrixOf basis (act g) = 1 ∧
      MatrixOf basis (act g) * (MatrixOf basis (act g))ᴴ = 1

def ProjectionRange : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (F : Submodule ℂ W),
    IsRangeProjection (MatrixOf basis F.starProjection.toLinearMap) (F.map (Coords basis).toLinearMap)

def ProjectionMask : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (F : Submodule ℂ W) (mask : Finset (Fin n)),
    (∀ j ∈ mask, basis j ∈ F) → (∀ j ∉ mask, basis j ∈ Fᗮ) →
      MatrixOf basis F.starProjection.toLinearMap = Matrix.diagonal (fun j => if j ∈ mask then 1 else 0)

def CoordinatesIrreducible : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) {G : Type} [Group G] (act : G →* End ℂ W),
    (∀ F : Submodule ℂ W, (∀ g x, x ∈ F → act g x ∈ F) → F = ⊥ ∨ F = ⊤) →
      MatrixIrreducible (fun g => MatrixOf basis (act g))

def CoordinatesInequivalent : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) {G : Type} [Group G]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    {k : ℕ} (other : OrthonormalBasis (Fin k) ℂ Y) (act : G →* End ℂ W) (otherAct : G →* End ℂ Y),
    (¬ ∃ L : Y ≃ₗ[ℂ] W, ∀ g x, L (otherAct g x) = act g (L x)) →
      MatrixInequivalent (fun g => MatrixOf basis (act g)) (fun g => MatrixOf other (otherAct g))

def EigenDiagonal : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (A : End ℂ W) (eigen : Fin n → ℝ),
    (∀ j, A (basis j) = (eigen j : ℂ) • basis j) →
      MatrixOf basis A = Matrix.diagonal (fun j => (eigen j : ℂ))

def DiagonalEnergy : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {n : ℕ} (basis : OrthonormalBasis (Fin n) ℂ W) (A : End ℂ W) (eigen : Fin n → ℝ),
    (∀ j, A (basis j) = (eigen j : ℂ) • basis j) →
    ∀ x : W, (⟪A x, x⟫_ℂ).re = ∑ j, eigen j * ‖Coords basis x j‖ ^ 2

end Step4PR333Expected.M43Coordinate
