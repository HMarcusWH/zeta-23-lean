import Zeta23.Step4Compression.Native.ThetaPrimeBands.RegularData
import Zeta23.Step4Compression.Native.ThetaPrimeBands.MeshArithmetic
import Zeta23.Step4Compression.Native.ThetaPrimeBands.EndpointSeparation

/- Literal rational specialization of ERH Definition 3.2 and the theta bridge
   Sections 4–5. Geometry is kept independent of arithmetic prime excess.
   This fixture also checks the actual prime weight, full support, mesh
   nodes, and quantitative endpoint statement. -/

noncomputable section
open scoped BigOperators
open MeasureTheory
open Zeta23.Step4Compression.Native.ThetaPrimeBands

namespace Round8ContinuationPrimeBandsExpected
open Classical

example (b : ClosedIntervalBand) : b.carrier =
    ⋃ i : Fin b.count, Set.Icc (b.left i) (b.right i) := rfl
example (E : Set ℝ) : logarithmicMeasure E = ∫ x in E, x⁻¹ := rfl
example (p : FixedParameters) (u : ℕ) : multiplicityScale p u = (p.q : ℝ) ^ u := rfl
example (p : FixedParameters) (u : ℕ) : horizonScale p u =
    multiplicityScale p u ^ (1 / (1 / 2 - p.δ)) := rfl
example (p : ℕ) : primeWeight p = ((p : ℝ) - 1) * Real.log p / (p : ℝ) ^ 2 := rfl
example (X s upper : ℝ) : primeIndexRange X s upper =
    Finset.range (⌊X * upper / s⌋₊ + 1) := rfl
example (X s upper : ℝ) (core : Set ℝ) : primeBandSum X s upper core =
    ∑ p ∈ Finset.range (⌊X * upper / s⌋₊ + 1),
      if p.Prime ∧ s * (p : ℝ) / X ∈ core
      then ((p : ℝ) - 1) * Real.log p / (p : ℝ) ^ 2 else 0 := rfl
example (p : FixedParameters) (u : ℕ) (core H : ClosedIntervalBand) :
    PrimeExcess p u core H = (∀ s ∈ H.carrier,
      Real.log p.q + multiplicityScale p u ^ (-1 + p.δ / 1000) ≤
        primeBandSum (horizonScale p u) s
          (multiplicityScale p u ^ (p.δ / 1000)) core.carrier) := rfl
example (D k : ℕ) : phaseNode D k =
    (((D : ℚ) + 1) * ((D : ℚ) + k)) / ((D : ℚ) * ((D : ℚ) + k + 1)) := rfl

/-- This constructor consumer rejects an added prime-excess field in regularity. -/
def E_regular_constructor (p : FixedParameters) (B : ℕ) (R : ℝ) (u : ℕ)
    (L core H : ClosedIntervalBand) : Prop :=
  core.carrier ⊆ L.carrier →
  L.carrier ⊆ Set.Icc (multiplicityScale p u ^ (-scaleKappa p.δ))
    (multiplicityScale p u ^ scaleKappa p.δ) →
  H.carrier ⊆ Set.Icc (multiplicityScale p u ^ (-scaleKappa p.δ))
    (multiplicityScale p u ^ scaleKappa p.δ) →
  PolynomialBandGeometry (multiplicityScale p u) B L →
  PolynomialBandGeometry (multiplicityScale p u) B core →
  PolynomialBandGeometry (multiplicityScale p u) B H →
  LogarithmicBandGeometry (multiplicityScale p u) R H →
  MultiplicativeFundamentalDomain p.q L →
  logarithmicMeasure L.carrier = Real.log p.q →
  (∀ x ∈ core.carrier, ∀ y ∉ L.carrier,
    multiplicityScale p u ^ (-(B : ℝ)) ≤ |x - y|) →
  logarithmicMeasure (L.carrier \ core.carrier) ≤ multiplicityScale p u ^ (-(3 : ℝ)) →
  RegularAt p B R u L core H
example (p : FixedParameters) (B : ℕ) (R : ℝ) (u : ℕ) (L core H : ClosedIntervalBand) :
    E_regular_constructor p B R u L core H := RegularAt.mk

def E_compact : Prop := ∀ b : ClosedIntervalBand, IsCompact b.carrier
example : E_compact := ClosedIntervalBand.compact

def E_scale : Prop := ∀ (p : FixedParameters) (u : ℕ),
  horizonScale p u ^ scaleA p.δ = multiplicityScale p u
example : E_scale := printed_scale_exact

def E_m_growth : Prop := ∀ p : FixedParameters,
  Filter.Tendsto (multiplicityScale p) Filter.atTop Filter.atTop
example : E_m_growth := multiplicity_scale_tendsto_atTop

def E_X_growth : Prop := ∀ p : FixedParameters,
  Filter.Tendsto (horizonScale p) Filter.atTop Filter.atTop
example : E_X_growth := horizon_scale_tendsto_atTop

def E_support : Prop := ∀ (X s upper : ℝ), 0 < X → 0 < s →
  ∀ core : Set ℝ, (∀ x ∈ core, x ≤ upper) → ∀ p : ℕ,
  s * (p : ℝ) / X ∈ core → p ∈ primeIndexRange X s upper
example : E_support := eligible_prime_in_range

def E_all_primes : Prop := ∀ (X s upper : ℝ), 0 < X → 0 < s →
  ∀ core : Set ℝ, (∀ x ∈ core, x ≤ upper) →
  HasSum (fun p : ℕ => if p.Prime ∧ s * (p : ℝ) / X ∈ core
    then primeWeight p else 0) (primeBandSum X s upper core)
example : E_all_primes := prime_band_hasSum

def E_cutoff_independent : Prop := ∀ (X s U V : ℝ), 0 < X → 0 < s →
  ∀ core : Set ℝ, (∀ x ∈ core, x ≤ U) → (∀ x ∈ core, x ≤ V) →
  primeBandSum X s U core = primeBandSum X s V core
example : E_cutoff_independent := prime_band_sum_independent_of_bound

def E_nonempty : Prop := ∀ (p : FixedParameters) (B : ℕ) (R : ℝ) (u : ℕ)
  (L core H : ClosedIntervalBand), 0 < u → 0 < R → RegularAt p B R u L core H →
  H.carrier.Nonempty
example : E_nonempty := regular_H_nonempty

def E_actual_prime : Prop := ∀ (p : FixedParameters) (u : ℕ)
  (core H : ClosedIntervalBand), PrimeExcess p u core H → ∀ s : ℝ, s ∈ H.carrier →
  ∃ r : ℕ, r.Prime ∧ s * (r : ℝ) / horizonScale p u ∈ core.carrier
example : E_actual_prime := prime_excess_has_eligible

def E_offset : Prop := ∀ (D k : ℕ), 0 < D →
  phaseNode D k = 1 + (k : ℚ) / ((D : ℚ) * ((D : ℚ) + k + 1))
example : E_offset := phase_node_offset

def E_increment : Prop := ∀ (D k : ℕ), 0 < D →
  phaseNode D (k + 1) - phaseNode D k =
    ((D : ℚ) + 1) / ((D : ℚ) * ((D : ℚ) + k + 1) * ((D : ℚ) + k + 2))
example : E_increment := phase_node_increment

def E_monotone : Prop := ∀ D : ℕ, 0 < D → StrictMono (phaseNode D)
example : E_monotone := phase_node_strictMono

def E_valuation : Prop := ∀ (p p' a b c d : ℕ),
  p.Prime → p'.Prime → p ≠ p' → ¬ p ∣ a → ¬ p ∣ d → p' * a * d ≠ p * c * b
example : E_valuation := prime_cross_numerator_ne

def E_spacing : Prop := ∀ (p p' a b c d : ℕ), 0 < b → 0 < d →
  p' * a * d ≠ p * c * b →
  1 / ((b : ℝ) * d) ≤ |(p' : ℝ) * ((a : ℝ) / b) - (p : ℝ) * ((c : ℝ) / d)|
example : E_spacing := rational_cross_spacing

def E_uniform_spacing : Prop := ∀ (p p' a b c d : ℕ) (M : ℝ),
  p.Prime → p'.Prime → p ≠ p' → ¬ p ∣ a → ¬ p ∣ d → 0 < b → 0 < d →
  (b : ℝ) ≤ M → (d : ℝ) ≤ M →
  1 / M ^ 2 ≤ |(p' : ℝ) * ((a : ℝ) / b) - (p : ℝ) * ((c : ℝ) / d)|
example : E_uniform_spacing := prime_endpoint_spacing

def E_at_most_one : Prop := ∀ (p p' a b c d : ℕ) (r ε Z M : ℝ),
  p.Prime → p'.Prime → p ≠ p' → ¬ p ∣ a → ¬ p ∣ d → 0 < b → 0 < d →
  (b : ℝ) ≤ M → (d : ℝ) ≤ M → 0 ≤ ε → (p : ℝ) ≤ Z → (p' : ℝ) ≤ Z →
  2 * Z * ε < 1 / M ^ 2 →
  ¬ (|r * (p : ℝ) - (a : ℝ) / b| ≤ ε ∧ |r * (p' : ℝ) - (c : ℝ) / d| ≤ ε)
example : E_at_most_one := distinct_primes_not_both_near_endpoints

end Round8ContinuationPrimeBandsExpected

#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.ClosedIntervalBand.compact
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.printed_scale_exact
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.multiplicity_scale_tendsto_atTop
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.horizon_scale_tendsto_atTop
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.eligible_prime_in_range
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.prime_band_hasSum
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.prime_band_sum_independent_of_bound
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.regular_H_nonempty
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.prime_excess_has_eligible
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.phase_node_offset
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.phase_node_increment
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.phase_node_strictMono
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.prime_cross_numerator_ne
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.rational_cross_spacing
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.prime_endpoint_spacing
#print axioms Zeta23.Step4Compression.Native.ThetaPrimeBands.distinct_primes_not_both_near_endpoints
