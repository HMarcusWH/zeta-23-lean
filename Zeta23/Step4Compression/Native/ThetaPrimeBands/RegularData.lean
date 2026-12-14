import Zeta23.Step4Compression.Native.ThetaPrimeBands.Scale
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Actual rational regular bands and a separate prime-excess condition

This is the rational specialization of ERH Definition 3.2 and equation (3.4),
at the printed scales of the archived theta bridge. A band is a finite union
of strictly separated closed intervals. Its alphabet of intervals, its
coordinates, and every geometric bound are actual data. Regularity contains
no prime-excess premise. No regular family or prime-excess witness is asserted
to exist here.

The prime sum has a support-derived finite bound. `eligible_prime_in_range`
proves that this bound includes every eligible prime, at every real positive
dilation. It is not a finite numerical approximation to an infinite sum.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory Classical

namespace Zeta23.Step4Compression.Native.ThetaPrimeBands

/-- Positive closed intervals with touching components already merged. -/
structure ClosedIntervalBand where
  count : ℕ
  left : Fin count → ℝ
  right : Fin count → ℝ
  left_pos : ∀ i, 0 < left i
  nondegenerate : ∀ i, left i < right i
  separated : ∀ i j, i < j → right i < left j

namespace ClosedIntervalBand

def carrier (b : ClosedIntervalBand) : Set ℝ :=
  ⋃ i : Fin b.count, Set.Icc (b.left i) (b.right i)

def endpoints (b : ClosedIntervalBand) : Set ℝ :=
  {x | ∃ i : Fin b.count, x = b.left i ∨ x = b.right i}

theorem mem_carrier (b : ClosedIntervalBand) (x : ℝ) :
    x ∈ b.carrier ↔ ∃ i : Fin b.count, b.left i ≤ x ∧ x ≤ b.right i := by
  simp [carrier]

theorem positive (b : ClosedIntervalBand) {x : ℝ} (hx : x ∈ b.carrier) : 0 < x := by
  obtain ⟨i, hi, _⟩ := (b.mem_carrier x).mp hx
  exact (b.left_pos i).trans_le hi

theorem compact (b : ClosedIntervalBand) : IsCompact b.carrier := by
  exact isCompact_iUnion (fun _ => isCompact_Icc)

theorem measurable (b : ClosedIntervalBand) : MeasurableSet b.carrier :=
  b.compact.isClosed.measurableSet

theorem component_unique (b : ClosedIntervalBand) (x : ℝ)
    (i j : Fin b.count) (hi : b.left i ≤ x ∧ x ≤ b.right i)
    (hj : b.left j ≤ x ∧ x ≤ b.right j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have := b.separated i j hij
    linarith
  · exact hij
  · have := b.separated j i hij
    linarith

end ClosedIntervalBand

/-- The literal logarithmic measure against real Lebesgue measure. -/
def logarithmicMeasure (E : Set ℝ) : ℝ := ∫ x in E, x⁻¹

/-- The prime and delta are fixed before any scale or band is chosen. -/
structure FixedParameters where
  q : ℕ
  q_prime : q.Prime
  δ : ℝ
  delta_valid : admissibleDelta δ

def multiplicityScale (p : FixedParameters) (u : ℕ) : ℝ := (p.q : ℝ) ^ u

def horizonScale (p : FixedParameters) (u : ℕ) : ℝ :=
  primeHorizon p.δ (multiplicityScale p u)

theorem multiplicity_scale_pos (p : FixedParameters) (u : ℕ) :
    0 < multiplicityScale p u := by
  exact pow_pos (by exact_mod_cast p.q_prime.pos) _

theorem multiplicity_scale_one_lt (p : FixedParameters) (u : ℕ) (hu : 0 < u) :
    1 < multiplicityScale p u := by
  exact one_lt_pow₀ (by exact_mod_cast p.q_prime.one_lt) hu.ne'

theorem horizon_scale_pos (p : FixedParameters) (u : ℕ) :
    0 < horizonScale p u :=
  Real.rpow_pos_of_pos (multiplicity_scale_pos p u) _

theorem printed_scale_exact (p : FixedParameters) (u : ℕ) :
    horizonScale p u ^ scaleA p.δ = multiplicityScale p u :=
  prime_horizon_pow_scaleA p.δ _ p.delta_valid (multiplicity_scale_pos p u)

theorem multiplicity_scale_tendsto_atTop (p : FixedParameters) :
    Filter.Tendsto (multiplicityScale p) Filter.atTop Filter.atTop := by
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.q_prime.one_lt)

theorem horizon_scale_tendsto_atTop (p : FixedParameters) :
    Filter.Tendsto (horizonScale p) Filter.atTop Filter.atTop := by
  have ha : 0 < 1 / scaleA p.δ := one_div_pos.mpr (scale_parameter_bounds p.δ p.delta_valid).1
  exact (tendsto_rpow_atTop ha).comp (multiplicity_scale_tendsto_atTop p)

/-- Polynomial interval count, ordinary lengths, and ordinary intervening gaps. -/
def PolynomialBandGeometry (m : ℝ) (B : ℕ) (b : ClosedIntervalBand) : Prop :=
  (b.count : ℝ) ≤ m ^ B ∧
  (∀ i, m ^ (-(B : ℝ)) ≤ b.right i - b.left i) ∧
  (∀ i j : Fin b.count, j.val = i.val + 1 →
    m ^ (-(B : ℝ)) ≤ b.left j - b.right i)

/-- All constants are fixed for the family, including those for the log gaps. -/
def LogarithmicBandGeometry (m R : ℝ) (b : ClosedIntervalBand) : Prop :=
  Real.log m / R ≤ (b.count : ℝ) ∧ (b.count : ℝ) ≤ R * Real.log m ∧
  (∀ i, 1 / R ≤ Real.log (b.right i) - Real.log (b.left i) ∧
    Real.log (b.right i) - Real.log (b.left i) ≤ R) ∧
  (∀ i j : Fin b.count, j.val = i.val + 1 →
    1 / R ≤ Real.log (b.left j) - Real.log (b.right i) ∧
    Real.log (b.left j) - Real.log (b.right i) ≤ R)

/-- Every positive orbit meets L; repeated representatives are endpoints. -/
def MultiplicativeFundamentalDomain (q : ℕ) (L : ClosedIntervalBand) : Prop :=
  (∀ x : ℝ, 0 < x → ∃ k : ℤ, (q : ℝ) ^ k * x ∈ L.carrier) ∧
  (∀ x ∈ L.carrier, ∀ k : ℤ, k ≠ 0 →
    (q : ℝ) ^ k * x ∈ L.carrier →
    x ∈ L.endpoints ∧ (q : ℝ) ^ k * x ∈ L.endpoints)

/-- Exact regularity at one scale, without an arithmetic excess hypothesis. -/
structure RegularAt (p : FixedParameters) (B : ℕ) (R : ℝ) (u : ℕ)
    (L core H : ClosedIntervalBand) : Prop where
  core_subset : core.carrier ⊆ L.carrier
  L_support : L.carrier ⊆ Set.Icc
    (multiplicityScale p u ^ (-scaleKappa p.δ))
    (multiplicityScale p u ^ scaleKappa p.δ)
  H_support : H.carrier ⊆ Set.Icc
    (multiplicityScale p u ^ (-scaleKappa p.δ))
    (multiplicityScale p u ^ scaleKappa p.δ)
  L_geometry : PolynomialBandGeometry (multiplicityScale p u) B L
  core_geometry : PolynomialBandGeometry (multiplicityScale p u) B core
  H_geometry : PolynomialBandGeometry (multiplicityScale p u) B H
  H_log_geometry : LogarithmicBandGeometry (multiplicityScale p u) R H
  fundamental : MultiplicativeFundamentalDomain p.q L
  L_log_measure : logarithmicMeasure L.carrier = Real.log p.q
  trim_distance : ∀ x ∈ core.carrier, ∀ y ∉ L.carrier,
    multiplicityScale p u ^ (-(B : ℝ)) ≤ |x - y|
  trim_loss : logarithmicMeasure (L.carrier \ core.carrier) ≤
    multiplicityScale p u ^ (-(3 : ℝ))

/-- An actual family with fixed regularity constants, valid eventually in u. -/
structure RegularFamily (p : FixedParameters) where
  L : ℕ → ClosedIntervalBand
  core : ℕ → ClosedIntervalBand
  H : ℕ → ClosedIntervalBand
  B : ℕ
  B_pos : 0 < B
  R : ℝ
  R_one_le : 1 ≤ R
  u₀ : ℕ
  regular : ∀ u, u₀ ≤ u → RegularAt p B R u (L u) (core u) (H u)

/-- The rational specialization of the unramified-prime weight. -/
def primeWeight (p : ℕ) : ℝ := ((p : ℝ) - 1) * Real.log p / (p : ℝ) ^ 2

/-- The actual support bound for a positive dilation, not a chosen cutoff. -/
def primeIndexRange (X s upper : ℝ) : Finset ℕ :=
  Finset.range (⌊X * upper / s⌋₊ + 1)

def primeBandSum (X s upper : ℝ) (core : Set ℝ) : ℝ := by
  classical
  exact ∑ p ∈ primeIndexRange X s upper,
    if p.Prime ∧ s * (p : ℝ) / X ∈ core then primeWeight p else 0

/-- All eligible primes occur in the finite sum by the actual support bound. -/
theorem eligible_prime_in_range (X s upper : ℝ) (hX : 0 < X) (hs : 0 < s)
    (core : Set ℝ) (hcore : ∀ x ∈ core, x ≤ upper)
    (p : ℕ) (hp : s * (p : ℝ) / X ∈ core) :
    p ∈ primeIndexRange X s upper := by
  have hbound := hcore _ hp
  have hmul : s * (p : ℝ) ≤ upper * X := (div_le_iff₀ hX).mp hbound
  have hnum : (p : ℝ) ≤ X * upper / s := by
    apply (le_div_iff₀ hs).mpr
    nlinarith
  have hnonneg : 0 ≤ X * upper / s := (Nat.cast_nonneg p).trans hnum
  have hfloor : p ≤ ⌊X * upper / s⌋₊ := (Nat.le_floor_iff hnonneg).mpr hnum
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hfloor)

/-- The finite expression is the sum over all primes, with proved convergence. -/
theorem prime_band_hasSum (X s upper : ℝ) (hX : 0 < X) (hs : 0 < s)
    (core : Set ℝ) (hcore : ∀ x ∈ core, x ≤ upper) :
    HasSum (fun p : ℕ => if p.Prime ∧ s * (p : ℝ) / X ∈ core
      then primeWeight p else 0) (primeBandSum X s upper core) := by
  classical
  apply hasSum_sum_of_ne_finset_zero
  intro p hp
  split_ifs with h
  · exact (hp (eligible_prime_in_range X s upper hX hs core hcore p h.2)).elim
  · rfl

/-- Any other upper bound containing the same core gives exactly the same sum. -/
theorem prime_band_sum_independent_of_bound (X s U V : ℝ)
    (hX : 0 < X) (hs : 0 < s) (core : Set ℝ)
    (hU : ∀ x ∈ core, x ≤ U) (hV : ∀ x ∈ core, x ≤ V) :
    primeBandSum X s U core = primeBandSum X s V core :=
  (prime_band_hasSum X s U hX hs core hU).unique
    (prime_band_hasSum X s V hX hs core hV)

theorem prime_weight_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ primeWeight p := by
  have hpone : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  unfold primeWeight
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hpone) (Real.log_nonneg hpone))
    (sq_nonneg _)

/-- Arithmetic excess is separate and uniform over all real dilations in H. -/
def PrimeExcess (p : FixedParameters) (u : ℕ)
    (core H : ClosedIntervalBand) : Prop :=
  ∀ s ∈ H.carrier,
    Real.log p.q + excessMargin p.δ (multiplicityScale p u) ≤
      primeBandSum (horizonScale p u) s
        (multiplicityScale p u ^ scaleKappa p.δ) core.carrier

/-- The regularity contract supplies actual compact bands and the printed scale. -/
theorem regular_band_contracts (p : FixedParameters) (B : ℕ) (R : ℝ) (u : ℕ)
    (L core H : ClosedIntervalBand) (h : RegularAt p B R u L core H) :
    IsCompact L.carrier ∧ IsCompact core.carrier ∧ IsCompact H.carrier ∧
    core.carrier ⊆ L.carrier ∧
    horizonScale p u ^ scaleA p.δ = multiplicityScale p u ∧
    MultiplicativeFundamentalDomain p.q L ∧
    logarithmicMeasure L.carrier = Real.log p.q := by
  exact ⟨L.compact, core.compact, H.compact, h.core_subset,
    printed_scale_exact p u, h.fundamental, h.L_log_measure⟩

/-- The prime support bound is valid for every dilation admitted by regularity. -/
theorem regular_eligible_prime_in_range (p : FixedParameters) (B : ℕ)
    (R : ℝ) (u : ℕ) (L core H : ClosedIntervalBand)
    (h : RegularAt p B R u L core H) (s : ℝ) (hs : s ∈ H.carrier)
    (r : ℕ) (hr : s * (r : ℝ) / horizonScale p u ∈ core.carrier) :
    r ∈ primeIndexRange (horizonScale p u) s
      (multiplicityScale p u ^ scaleKappa p.δ) := by
  apply eligible_prime_in_range _ _ _ (horizon_scale_pos p u) (H.positive hs)
    core.carrier _ r hr
  intro x hx
  exact (h.L_support (h.core_subset hx)).2

/-- Positive scales force an actual dilation; regularity cannot use an empty H. -/
theorem regular_H_nonempty (p : FixedParameters) (B : ℕ) (R : ℝ) (u : ℕ)
    (L core H : ClosedIntervalBand) (hu : 0 < u) (hR : 0 < R)
    (h : RegularAt p B R u L core H) : H.carrier.Nonempty := by
  have hlog : 0 < Real.log (multiplicityScale p u) :=
    Real.log_pos (multiplicity_scale_one_lt p u hu)
  have hcount : 0 < H.count := by
    have hpos := (div_pos hlog hR).trans_le h.H_log_geometry.1
    exact_mod_cast hpos
  let i : Fin H.count := ⟨0, hcount⟩
  exact ⟨H.left i, (H.mem_carrier _).mpr ⟨i, le_rfl, (H.nondegenerate i).le⟩⟩

/-- A positive excess at a dilation requires an actual prime in the trimmed core. -/
theorem prime_excess_has_eligible (p : FixedParameters) (u : ℕ)
    (core H : ClosedIntervalBand) (h : PrimeExcess p u core H)
    (s : ℝ) (hs : s ∈ H.carrier) :
    ∃ r : ℕ, r.Prime ∧ s * (r : ℝ) / horizonScale p u ∈ core.carrier := by
  have hq : (1 : ℝ) < p.q := by exact_mod_cast p.q_prime.one_lt
  have hη : 0 < excessMargin p.δ (multiplicityScale p u) :=
    Real.rpow_pos_of_pos (multiplicity_scale_pos p u) _
  have hpos : 0 < primeBandSum (horizonScale p u) s
      (multiplicityScale p u ^ scaleKappa p.δ) core.carrier :=
    (add_pos (Real.log_pos hq) hη).trans_le (h s hs)
  by_contra hnone
  have hzero : primeBandSum (horizonScale p u) s
      (multiplicityScale p u ^ scaleKappa p.δ) core.carrier = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    split_ifs with hyes
    · exact (hnone ⟨r, hyes⟩).elim
    · rfl
  linarith

end Zeta23.Step4Compression.Native.ThetaPrimeBands
