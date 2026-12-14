import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55ActualInvariants

/-! M55: the local and Archimedean results read the identical finite trace.
Keep the actual state supply and term-count costs visible. Uncompiled. -/
noncomputable section
open Fintype Finset Function Real Data Parameters
open scoped BigOperators Pointwise
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P : Parameters} (D : Data P)

/-- Construct the fixed trace and pay all local tests; the trivial-twist Archimedean result can be paid
from the same witness list. No assumption of the old two period bounds. -/
theorem m55_fixed_trace_local {ϑ : D.MFoldTwist} {n : ℕ} {Λ : GridDatum ϑ}
    (hΛ : IsTidy n (D.path D.m) Λ) {y} (hy : FixedByEndLevels ϑ y) :
    ∃ N : ℕ, N ≠ 0 ∧ (N:ℝ) ≤ exp (D.x^99*D.b^2) ∧
    ∃ q ≤ tupleBound ϑ ^ n, ∃ a : Fin (D.M55TermCount ϑ q) → ℂ,
      (∀ i, a i ∈ D.M55TerminalSet ϑ y) ∧ (endPeriod Λ y = ∑ i, a i) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.levelNorm →
        (∀ z g, weylGauge _ (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) →
        (∀ i, ‖ιₚ ((N:ℂ)*a i)‖ ≤ 1) ∧ ‖ιₚ ((N:ℂ)*endPeriod Λ y)‖ ≤ 1) := by
  obtain ⟨N,hN,hNG,hL⟩ := D.m55_local_invariant_supply
  obtain ⟨q,hq,a,ha,heq⟩ := D.m55_actual_trace ϑ hΛ hy
  refine ⟨N,hN,hNG,q,hq,a,ha,heq,?_⟩
  intro p _ _ hp hk
  obtain ⟨S,hS,hA⟩ := hL hp hk
  have hj : ∀ i, ‖ιₚ ((N:ℂ)*a i)‖ ≤ 1 := fun i =>
    D.m55_terminal_test ϑ y S hS ιₚ (N:ℂ) 1 hA (a i) (ha i)
  refine ⟨hj,?_⟩
  rw [heq]
  exact m55_finite_local_bound ιₚ (N:ℂ) a 1 IsUltrametricDist.norm_add_le_max (by norm_num) hj

/-- Same literal trace with its existing a, not a second selection. -/
theorem m55_arch_of_fixed_trace {Λ : GridDatum (1:D.MFoldTwist)} {y}
    (q : ℕ) (a : Fin (D.M55TermCount 1 q) → ℂ)
    (ha : ∀ i, a i ∈ D.M55TerminalSet 1 y) (heq : endPeriod Λ y = ∑ i, a i)
    (σ : ℂ ≃+* ℂ) (B : Bool → ℝ)
    (hk : ∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) :
    let R := (exp (D.x^99*D.b^2))^(2*D.m+1)*√(B false)*√(B true)
    (∀ i, ‖σ (a i)‖ ≤ R) ∧
      ‖σ (endPeriod Λ y)‖ ≤ (D.M55TermCount 1 q:ℝ)*R := by
  let R := (exp (D.x^99*D.b^2))^(2*D.m+1)*√(B false)*√(B true)
  obtain ⟨S,hS,hA⟩ := D.m55_arch_invariant_supply σ B hk
  have hσ (z : ℂ) : σ.toRingHom z = σ z := rfl
  have hj : ∀ i, ‖σ (a i)‖ ≤ R := by
    intro i
    simpa only [one_mul, hσ] using D.m55_terminal_test 1 y S hS σ.toRingHom 1 R
      (fun hv' hv => by simpa only [one_mul, hσ] using hA hv' hv) (a i) (ha i)
  refine ⟨hj,?_⟩
  rw [heq]
  simpa only [one_mul, hσ, Fintype.card_fin] using m55_finite_arch_bound σ.toRingHom 1 a R
    (fun i => by simpa only [one_mul, hσ] using hj i)

/-- Actual two-sided receipt at the trivial twist. The local and all
Archimedean projections use the same summands a, q and input pair y. -/
theorem m55_two_sided_trace {n : ℕ} {Λ : GridDatum (1:D.MFoldTwist)}
    (hΛ : IsTidy n (D.path D.m) Λ) {y} (hy : FixedByEndLevels 1 y) :
    ∃ N : ℕ, N ≠ 0 ∧ (N:ℝ) ≤ exp (D.x^99*D.b^2) ∧
    ∃ q ≤ tupleBound (1:D.MFoldTwist) ^ n, ∃ a : Fin (D.M55TermCount 1 q) → ℂ,
      (∀ i, a i ∈ D.M55TerminalSet 1 y) ∧ (endPeriod Λ y = ∑ i, a i) ∧
      (∀ p : ℕ, ∀ [Fact p.Prime] [PadicPlace p], p.Coprime (1:D.MFoldTwist).levelNorm →
        (∀ z g, weylGauge _ (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) →
        (∀ i, ‖ιₚ ((N:ℂ)*a i)‖ ≤ 1) ∧ ‖ιₚ ((N:ℂ)*endPeriod Λ y)‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (B : Bool → ℝ),
        (∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) →
        let R := (exp (D.x^99*D.b^2))^(2*D.m+1)*√(B false)*√(B true)
        (∀ i, ‖σ (a i)‖ ≤ R) ∧ ‖σ (endPeriod Λ y)‖ ≤ (D.M55TermCount 1 q:ℝ)*R) := by
  obtain ⟨N,hN,hNG,q,hq,a,ha,heq,hlocal⟩ := D.m55_fixed_trace_local hΛ hy
  exact ⟨N,hN,hNG,q,hq,a,ha,heq,hlocal,
    fun σ B hk => D.m55_arch_of_fixed_trace q a ha heq σ B hk⟩

end Data
