import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

/-!
The four inputs below are *proved* in the local, attributed OAI sources.
This specialization of the comparison argument uses their actual scale and
price conventions. It does not import the upstream terminal modules.
The proof of eventual exclusion is adapted from OpenAI's Comparison/CriticalLine.
-/

namespace Zeta23.S5Transfer

open Filter OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Fix the digit prime and prices first. Once all scale parameters and the
automorphism are fixed, sufficiently large regular scales cannot have excess. -/
theorem eventual_no_excess (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (cheb : Chebotarev K) (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (params : ScaleParams) (g : Gal(K/ℚ)) :
    ∀ᶠ s in Scale.large Q.q params, ¬ s.Excess g := by
  obtain ⟨H, J, upper⟩ := arithmeticBound K cheb Q
  obtain ⟨C, lower⟩ := gainLowerBound K Q hq params H J
  obtain ⟨B, cap⟩ := upper params g C
  filter_upwards [lower (B + 1), cap] with s built bounded
  intro excess
  obtain ⟨E, _, _, ι, _, n, _, V, lows, y, adm, big⟩ := built
  exact (lt_add_one B).not_ge (big.trans (bounded excess adm))

/-- The nonclassical arithmetic enters only through the four local suppliers. -/
theorem tensor_critical_line : CriticalLine := by
  by_contra fails
  obtain ⟨K, _, _, _, cheb, frequent⟩ := primeTarget fails
  obtain ⟨Q, hq⟩ := hasDigitPrimes K 1000000
  obtain ⟨g, params, often⟩ := frequent Q.q Q.prime_q
  exact often (eventual_no_excess K cheb Q hq.le params g)

/-- Specialize the proved continuation statement to the rational field. -/
theorem tensor_rh : _root_.RiemannHypothesis :=
  CriticalLine.riemannHypothesis tensor_critical_line

end Zeta23.S5Transfer

#print axioms Zeta23.S5Transfer.eventual_no_excess
#print axioms Zeta23.S5Transfer.tensor_critical_line
#print axioms Zeta23.S5Transfer.tensor_rh
