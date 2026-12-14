import Zeta23Arithmetic.New.Heights.Heights
import Zeta23Arithmetic.Research.Step4Compression.Continuation.ST28HeightRoot
import Mathlib.NumberTheory.Padics.Complex

/-! Actual adelic height witnesses and labelled normalizer compression from
ST28 §3. The same rooted family is used for the signed height and every local
embedding, including the conjugate pairing embedding. -/

open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- The source height divides by a positive degree for a pointwise power. -/
theorem st28_heightLe_of_pointwise_pow_eq (X Y : PrimePadicIso → ℂ) (k : ℕ) (C : ℝ)
    (hk : 0 < k) (hXY : ∀ ι, X ι ^ k = Y ι) (h : HeightLe C Y) :
    HeightLe (C / k) X :=
  st28_height_witness_root (fun ι : PrimePadicIso ↦ PadicAlgCl ι.1)
    (fun ι ↦ ι.1) (fun ι ↦ ι.2.toRingHom) X Y k C hk hXY h

private theorem normalizer_power {A : Type*} (s : Finset A) (γ : A → ℂ)
    (w : ℂ) (k : ℕ) (hw : w ^ k = ∏ a ∈ s, γ a) :
    ((Complex.ofReal (‖w‖ ^ 2))⁻¹) ^ k =
      ∏ a ∈ s, (Complex.ofReal (‖γ a‖ ^ 2))⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, ← pow_mul, Nat.mul_comm 2 k,
    pow_mul, ← norm_pow, hw, norm_prod, ← Finset.prod_pow,
    Complex.ofReal_prod, ← Finset.prod_inv_distrib]

/-- A positive-degree root of the product of the fixed labelled factors
carries their average height and the exact multiplicative local price. -/
theorem st28_labelled_normalizer_height {A : Type*} (s : Finset A) (k : ℕ)
    (γ : A → PrimePadicIso → ℂ) (g : A → ℝ) (hk : 0 < k)
    (hγ : ∀ a ∈ s, ∀ ι, γ a ι ≠ 0)
    (hg : ∀ a ∈ s, HeightLe (g a) (fun ι ↦ (Complex.ofReal (‖γ a ι‖ ^ 2))⁻¹)) :
    ∃ Γ : PrimePadicIso → ℂ,
      (∀ ι, Γ ι ≠ 0) ∧
      (∀ ι, Γ ι ^ k = ∏ a ∈ s, γ a ι) ∧
      HeightLe ((∑ a ∈ s, g a) / k) (fun ι ↦ (Complex.ofReal (‖Γ ι‖ ^ 2))⁻¹) ∧
      ∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]), ‖j (Γ ι)‖ ^ k = ∏ a ∈ s, ‖j (γ a ι)‖ := by
  choose Γ hΓ using fun ι ↦ IsAlgClosed.exists_pow_nat_eq (∏ a ∈ s, γ a ι) hk
  refine ⟨Γ, ?_, hΓ, ?_, ?_⟩
  · intro ι hz
    exact (Finset.prod_ne_zero_iff.mpr fun a ha ↦ hγ a ha ι)
      (by simpa only [hz, zero_pow hk.ne'] using (hΓ ι).symm)
  · refine st28_heightLe_of_pointwise_pow_eq
      (fun ι ↦ (Complex.ofReal (‖Γ ι‖ ^ 2))⁻¹)
      (∏ a ∈ s, fun ι ↦ (Complex.ofReal (‖γ a ι‖ ^ 2))⁻¹)
      k (∑ a ∈ s, g a) hk ?_ (HeightLe.prod (s := s) hg)
    intro ι
    simpa only [Finset.prod_apply] using normalizer_power s (fun a ↦ γ a ι) (Γ ι) k (hΓ ι)
  · intro ι j
    rw [← norm_pow, ← map_pow, hΓ, map_prod, norm_prod]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
