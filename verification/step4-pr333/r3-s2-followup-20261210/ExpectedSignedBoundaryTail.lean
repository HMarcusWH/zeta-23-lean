import Zeta23Arithmetic.Research.Step4Compression.Continuation.CharacterZeroBandCount
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Literal actual-source tail expectation. Frozen before the candidate. This
has no nonvanishing, twist-avoidance, unspecified count-constant, or supplied
tail-estimate premise. It bounds grouped signed residues for the same prime d.
No proof or qualification status is asserted by this definition. -/

noncomputable section
open scoped Topology
open Zeta23.OPICATerminal.Weighted

namespace R3S2FollowupExpected

def EntireLBoundaryTailExplicit : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ), 5 ≤ N →
    (∑' ρ : {z : ℂ // 0 < z.re ∧ z.re < 1},
      if ρ.1.re = (7 : ℝ) / 8 ∧ (N : ℝ) ≤ |ρ.1.im|
        then (analyticOrderNatAt (entireL χ) ρ.1 : ℝ) / ‖ρ.1 * (1 - ρ.1)‖
        else 0) ≤
      2 / (Real.log ((19 : ℝ) / 13) * ((N : ℝ) - 1)) *
        (Real.log (24 * (q : ℝ) * ((N : ℝ) + 5)) + 1)

def SignedBoundaryTailExplicit : Prop :=
  ∀ (d : Nat.Primes) (N : ℕ), 5 ≤ N →
    (∑' ρ : {z : ℂ // 0 < z.re ∧ z.re < 1},
      if ρ.1.re = (7 : ℝ) / 8 ∧ (N : ℝ) ≤ |ρ.1.im|
        then ‖weightedResidue d ρ.1‖ else 0) ≤
      2 / (Real.log ((19 : ℝ) / 13) * ((N : ℝ) - 1)) *
        (2 * Real.log (24 * 18480 * ((N : ℝ) + 5)) + Real.log (d : ℝ) + 2)

end R3S2FollowupExpected
