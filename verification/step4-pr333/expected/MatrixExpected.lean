import Mathlib
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Step4PR333Expected.Matrix

/-- Finite orthonormal coordinates in the actual metric. Invertibility
of the prefix Gram is the nonsingular branch only. -/
def Q01 : Prop :=
  ∀ (d n k : ℕ) (Y : Matrix (Fin d) (Fin n) ℂ)
    (Z : Matrix (Fin d) (Fin k) ℂ) [Invertible (Yᴴ*Y)],
    let A := Yᴴ*Y
    let B := Yᴴ*Z
    let C := Zᴴ*Z
    let P := Y*A⁻¹*Yᴴ
    let S := C-Bᴴ*A⁻¹*B
    Pᴴ=P ∧ P*P=P ∧
    LinearMap.range P.mulVecLin=LinearMap.range Y.mulVecLin ∧
    S=((1-P)*Z)ᴴ*((1-P)*Z) ∧ S.PosSemidef ∧
    (fromBlocks A B Bᴴ C).det=A.det*S.det

def Q02 : Prop :=
  ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin k) ℂ) (C : Matrix (Fin k) (Fin k) ℂ),
    (fromBlocks A B Bᴴ C).PosSemidef → A.det=0 →
    (fromBlocks A B Bᴴ C).det=0

def Q03 : Prop :=
  ∀ (k : ℕ) (S : Matrix (Fin k) (Fin k) ℂ), S.PosSemidef →
    0≤S.det ∧ (k=0 → S.det=1) ∧
    (0<k → S.det.re ≤ (S.trace.re/(k:ℝ))^k)

end Step4PR333Expected.Matrix
