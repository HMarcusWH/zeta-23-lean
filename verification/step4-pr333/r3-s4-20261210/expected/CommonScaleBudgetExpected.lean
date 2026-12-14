import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance

/-!
R3-04 S4 independent literal expectations, authored before the candidate.
The statements expand the actual retained and hybrid exponent sums. No
candidate module or future candidate definition is imported. These are
propositions, not proofs or an independent M48 supplier.

Arithmetic definitions and retained estimates are credited to
Levent Alpöge / Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
-/

noncomputable section
open Finset Module Parameters Real Submodule LevelPlaces.LevelForm
open scoped BigOperators

namespace R3S4CommonScaleExpected
open Zeta23Arithmetic.Research.Step4Compression.Continuation

def archimedean_credit : Prop :=
  ∀ {P : Parameters} (D : Data P) (q : ℚ), 0 < q → ∀ C : ℝ,
    log q + C ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      (D.retainedScaleExponent l : ℝ) * log l →
    ∃ S ⊆ D.integralRamified, span ℂ S = ⊤ ∧
      ∀ φ ∈ S, ∀ s (σ : ℂ ≃+* ℂ),
        (D.Θ 1 (((q : ℂ) • D.projectedPoincare s) φ)).normSqAt σ ≤
          exp (D.mainHeight - D.m * D.remainder + D.logB * D.budget - 2 * C)

def exact_hybrid_scale : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ q > (0 : ℚ),
      log q = ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        (D.hybridScaleExponent l : ℝ) * log l ∧
      ∀ l [Fact l.Prime],
        ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ D.hybridScaleExponent l

def hybrid_credit_bounds : Prop :=
  ∀ {P : Parameters} (D : Data P),
    0 ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l ∧
    log P.d ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l ∧
    (∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l) ≤
        (2 / 3 : ℝ) * D.budget

def served_residual_clearance : Prop :=
  ∀ (D : Data m48ServedParameters) (u : ℕ),
    (u : ℝ) * log (535919 : ℝ) ≤
      ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l →
    (D.logB ^ 41 - (5 / 3 : ℝ)) * D.budget <
      ((D.m48ProjectedClearance 535919 - u : ℕ) : ℝ) * log (535919 : ℝ)

def served_integer_rescaling : Prop :=
  ∀ (D : Data m48ServedParameters) (c u : ℕ),
    0 < c → 535919 ^ u ∣ c →
    log (c : ℝ) ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
      ((D.retainedScaleExponent l : ℝ) - D.hybridScaleExponent l) * log l →
    (D.logB ^ 41 - (5 / 3 : ℝ)) * D.budget <
      ((D.m48ProjectedClearance 535919 - u : ℕ) : ℝ) * log (535919 : ℝ)

end R3S4CommonScaleExpected
