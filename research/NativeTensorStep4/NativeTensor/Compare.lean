import NativeTensor.Witness
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

/-! Adapted from the OpenAI comparison, see NOTICE. Compare inside an alleged
failure. Neither a critical-line statement nor a displacement value
is returned. The two bounds are explicit arguments to this lemma. -/

namespace Zeta23.NativeTensor
open Filter OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Only one choice of K, Q, g and P is tested in an application. -/
theorem incompatible (upperInput : ArithmeticBound) (lowerInput : GainLowerBound)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (cheb : Chebotarev K)
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (P : ScaleParams) (g : Gal(K/ℚ))
    (often : ∃ᶠ s in Scale.large Q.q P, s.Excess g) : False := by
  obtain ⟨H, Jprice, upper⟩ := upperInput K cheb Q
  obtain ⟨C, lower⟩ := lowerInput K Q hq P H Jprice
  obtain ⟨B, cap⟩ := upper P g C
  refine often ?_
  filter_upwards [lower (B + 1), cap] with s built bounded
  intro excess
  obtain ⟨E, _, _, ι, _, n, _, V, lows, y, adm, big⟩ := built
  exact (lt_add_one B).not_ge (big.trans (bounded excess adm))

end Zeta23.NativeTensor
#print axioms Zeta23.NativeTensor.incompatible
