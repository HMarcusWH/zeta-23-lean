import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Mul

/-! The finite integer denominator step in ST31, §2.2. The actual
Weyl–Fock identity and a divisor of the coefficient weights are inputs. -/

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

open scoped BigOperators

/-- Strip a nonzero common divisor of the entries of the integral right factor
from both sides of a scaled identity. A diagonal entry witnesses divisibility
of the original scale. -/
theorem st31_divide_scaled_identity {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (G F : Matrix I I ℤ) (d h : ℤ) (hd : d ≠ 0)
    (hGF : G * F = h • (1 : Matrix I I ℤ)) (hF : ∀ i j, d ∣ F i j) :
    d ∣ h ∧ ∃ Q : Matrix I I ℤ, G * Q = (h / d) • (1 : Matrix I I ℤ) := by
  let i : I := Classical.choice inferInstance
  have hdiag : (∑ k, G i k * F k i) = h := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix I I ℤ ↦ M i i) hGF
  have hh : d ∣ h := by
    rw [← hdiag]
    exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hF k i) _
  let Q : Matrix I I ℤ := fun i j ↦ F i j / d
  refine ⟨hh, Q, ?_⟩
  ext i j
  apply mul_left_cancel₀ hd
  calc
    d * (G * Q) i j = (G * F) i j := by
      change d * (∑ k : I, G i k * (F k j / d)) = ∑ k : I, G i k * F k j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc
        d * (G i k * (F k j / d)) = G i k * (d * (F k j / d)) := by ac_rfl
        _ = G i k * F k j := by rw [Int.mul_ediv_cancel' (hF k j)]
    _ = d * ((h / d) • (1 : Matrix I I ℤ)) i j := by
      rw [hGF]
      simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Int.mul_ediv_cancel' hh]

/-- In the finite weighted Fock expansion, a common divisor of the weights
pays the same divisor in the scale of the integral matrix identity. -/
theorem st31_weighted_fock_scale {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] (G : Matrix I I ℤ) (weight : A → ℤ) (c : I → A → ℤ) (d h : ℤ)
    (hd : d ≠ 0) (hweight : ∀ a, d ∣ weight a)
    (hGF : G * (Matrix.of fun i j ↦ ∑ a, weight a * c i a * c j a) =
      h • (1 : Matrix I I ℤ)) :
    d ∣ h ∧ ∃ Q : Matrix I I ℤ, G * Q = (h / d) • (1 : Matrix I I ℤ) := by
  exact st31_divide_scaled_identity G _ d h hd hGF fun i j ↦ Finset.dvd_sum fun a _ ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hweight a) (c i a)) (c j a)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
