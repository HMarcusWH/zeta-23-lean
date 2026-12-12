import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The block determinant identity used to compare a selected integral pullback
with its image lattice. The identities of the two lower blocks are explicit
inputs. -/

namespace Zeta23.Step4Compression.Common

open Matrix

/-- Compare the pullback and image determinants before taking valuations.
The lower-left block vanishes on the selected kernel columns. -/
theorem selected_block_determinant
    {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (map : Matrix κ ι R) (basis : Matrix κ κ R)
    (kernel : Matrix ι ι R) (lift : Matrix ι κ R)
    (kernelCoefficients : Matrix κ ι R) (liftCoefficients image : Matrix κ κ R)
    (hKernel : map * kernel + basis * kernelCoefficients = 0)
    (hImage : map * lift + basis * liftCoefficients = image) :
    kernel.det * image.det =
      basis.det * (Matrix.fromBlocks kernel lift kernelCoefficients liftCoefficients).det := by
  have hBlocks :
      Matrix.fromBlocks (1 : Matrix ι ι R) 0 map basis *
          Matrix.fromBlocks kernel lift kernelCoefficients liftCoefficients =
        Matrix.fromBlocks kernel lift 0 image := by
    rw [Matrix.fromBlocks_multiply, hKernel, hImage]
    simp
  have hDet := congrArg Matrix.det hBlocks.symm
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hDet
  exact hDet

/-- If every vector in the integral pullback factors through the chosen
kernel columns, their determinant divides the determinant of any clearing
row list. The argument allows a singular input map. -/
theorem selected_pullback_determinant_dvd
    {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    (map : Matrix κ ι R) (basis : Matrix κ κ R) (kernel test : Matrix ι ι R)
    (factor : ∀ x y, map *ᵥ x = basis *ᵥ y → ∃ c, kernel *ᵥ c = x)
    (clears : ∀ i, ∃ y, map *ᵥ (test i) = basis *ᵥ y) :
    kernel.det ∣ test.det := by
  have existsCoefficients (i : ι) : ∃ c, kernel *ᵥ c = test i := by
    obtain ⟨y, hy⟩ := clears i
    exact factor (test i) y hy
  let coefficients (i : ι) : ι → R := Classical.choose (existsCoefficients i)
  have hColumn (i : ι) : kernel *ᵥ coefficients i = test i :=
    Classical.choose_spec (existsCoefficients i)
  have hMatrix : kernel * (Matrix.of coefficients)ᵀ = testᵀ := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hColumn j) i
  exact ⟨((Matrix.of coefficients)ᵀ).det, by
    rw [← Matrix.det_mul, hMatrix, Matrix.det_transpose]⟩

end Zeta23.Step4Compression.Common
