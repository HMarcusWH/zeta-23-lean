import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Algebraic determinant factor, not yet the full Hilbert realization or
all-embedding completion. This helper is not the whole S4.Q01 contract. -/
namespace Zeta23Arithmetic.Research.Step4Compression.S4Q

theorem gram_block_schur_quotient_det_algebraic {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (D : Matrix n n ℂ) [Invertible A] :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * ⅟A * B).det :=
  Matrix.det_fromBlocks₁₁ A B C D

end Zeta23Arithmetic.Research.Step4Compression.S4Q
