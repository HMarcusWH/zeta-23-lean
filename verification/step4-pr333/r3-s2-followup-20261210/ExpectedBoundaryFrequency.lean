import Zeta23Arithmetic.Research.Step4Compression.Continuation.PrimeErrorClosedEndpoint
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Literal follow-up expectations frozen before the candidate. The actual
signed residue and centered prime error are retained. The nonvanishing premise
is explicit; no Cesaro, symmetry, or positive-definiteness premise is supplied.
These expectations carry no qualification or scientific admission. -/

noncomputable section
open Filter Complex MeasureTheory
open scoped Topology Interval ComplexOrder
open Zeta23.OPICATerminal.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace R3S2FollowupExpected

def ActualBoundaryCesaro : Prop :=
  ∀ (hNV : SevenEighthsNonvanishing) (d : Nat.Primes), AllowedPrime d →
    ∀ τ : ℝ,
      Tendsto (fun L : ℝ => (L : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..L,
          ((Real.exp (t / 8) * primeError (d : ℕ) 18480 (Real.exp t) : ℝ) : ℂ) *
            Complex.exp (-((τ * t : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 (weightedResidue d ((7 : ℂ) / 8 + (τ : ℂ) * Complex.I)))

def ActualBoundaryFrequencyPSD : Prop :=
  ∀ (hNV : SevenEighthsNonvanishing) (d : Nat.Primes), AllowedPrime d →
    (∀ᶠ x : ℝ in atTop,
      primeError (d : ℕ) 18480 x ≤ x ^ (-(1 : ℝ) / 8)) →
    ∀ (n : ℕ) (freq : Fin n → ℝ), Function.Injective freq →
      Matrix.PosSemidef (fun i j : Fin n =>
        (if i = j then (1 : ℂ) else 0) -
          weightedResidue d ((7 : ℂ) / 8 + ((freq i - freq j : ℝ) : ℂ) * Complex.I))

end R3S2FollowupExpected
