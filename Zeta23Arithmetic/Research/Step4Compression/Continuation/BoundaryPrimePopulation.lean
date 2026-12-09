import Zeta23.Step4Compression.Analytic.Perron.BoundaryResidues
import Zeta23.Step4Compression.Analytic.Perron.FiniteAbel
import Zeta23.Step4Compression.Analytic.Perron.ResidueSummability
import Zeta23Arithmetic.Research.Step4Compression.Continuation.FixedPrimePopulation
import Zeta23.Step4Compression.Weighted.CompleteWindow

/-! The fixed-conductor consequences of a shifted, centered explicit formula.
The analytic identity for the actual character sums is an explicit input.
The endpoint energy keeps the prime-dependent amplitude. -/

noncomputable section
open Real Filter Set
open Zeta23.Step4Compression.Analytic.Perron
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common
open Zeta23.Step4Compression.Weighted Zeta23.Step4Compression.Weighted.S1

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Identify the smoothed kernel with the project's centered error, including
the cutoff at an integer and the exact logarithmic-derivative constant. -/
theorem primeError_centered_kernel (d M : ℕ) [Fact d.Prime] [NeZero M]
    (x : ℝ) (hx : 0 < x) :
    primeError d M x =
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, lambdaClass d M k * (1 / (k : ℝ) - 1 / x))
        - x.log / M.totient - (logDerivMean d M 1).re := by
  unfold primeError lambdaSum
  simp only [pow_zero, pow_one, mul_one, div_one]
  rw [smoothed_kernel_sum (lambdaClass d M) x hx]

/-- The arithmetic error in partial-sum coordinates, with the original
logarithmic derivative and logarithm subtracted at the same cutoff. -/
theorem primeError_centered_integral (d M : ℕ) [Fact d.Prime] [NeZero M]
    (x : ℝ) (hx : 1 ≤ x) :
    primeError d M x =
      (∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, lambdaClass d M k) / t ^ 2)
        - x.log / M.totient - (logDerivMean d M 1).re := by
  rw [primeError_centered_kernel d M x (zero_lt_one.trans_le hx),
      finite_abel_perron (lambdaClass d M) hx]

/-- Each residue uses the signed logarithmic-derivative multiplicity divided
by the two Perron denominators. A bound on the shifted line at 1/16 and the
closed zero strip give the endpoint with no loss in the exponent. -/
theorem primeError_eighth_of_shifted_formula {ι : Type*}
    (d M : ℕ) [Fact d.Prime] [NeZero M] (ρ mult : ι → ℂ) (V : ℝ → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hzeros : ∀ i, (ρ i).re ≤ 7/8)
    (hsum : Summable fun i => ‖mult i / (ρ i * (ρ i - 1))‖)
    (hline : ∀ᶠ x : ℝ in atTop, ‖V x‖ ≤ C * x ^ ((1 : ℝ)/16 - 1))
    (hformula : ∀ᶠ x : ℝ in atTop, (primeError d M x : ℂ) = V x +
      ∑' i, (mult i / (ρ i * (ρ i - 1))) * (x : ℂ) ^ (ρ i - 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, |primeError d M x| ≤ K * x ^ (-(1:ℝ)/8) :=
  eighth_bound_of_centered_formula (primeError d M) ρ mult V C hC hzeros hsum hline hformula

/-- The absolutely convergent sum is obtained from the number of zero
occurrences in each unit band. No summability assumption is needed here. -/
theorem primeError_eighth_of_counted_formula {ι : Type*}
    (d M : ℕ) [Fact d.Prime] [NeZero M] (ρ mult : ι → ℂ) (V : ℝ → ℂ)
    [∀ n : ℕ, Fintype {i : ι // zeroHeightBand (ρ i) = n}]
    {B K C : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hstrip : ∀ i, 1/8 ≤ (ρ i).re ∧ (ρ i).re ≤ 7/8)
    (hcoeff : ∀ i, ‖mult i‖ ≤ B)
    (hcount : ∀ n : ℕ, (Fintype.card {i : ι // zeroHeightBand (ρ i) = n} : ℝ) ≤
      K * Real.log ((n : ℝ)+2))
    (hline : ∀ᶠ x : ℝ in atTop, ‖V x‖ ≤ C * x ^ ((1 : ℝ)/16 - 1))
    (hformula : ∀ᶠ x : ℝ in atTop, (primeError d M x : ℂ) = V x +
      ∑' i, (mult i / (ρ i * (ρ i - 1))) * (x : ℂ) ^ (ρ i - 1)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, |primeError d M x| ≤ L * x ^ (-(1:ℝ)/8) :=
  primeError_eighth_of_shifted_formula d M ρ mult V C hC (fun i => (hstrip i).2)
    (summable_norm_residue_of_cardinality_count ρ mult hstrip hB hK hcoeff hcount) hline hformula

/-- A fixed power tail gives an energy bound including the limiting κ. -/
theorem good_of_fixed_power_bound (d : Nat.Primes) (hd : AllowedPrime d)
    {α C κ : ℝ} (hα : α < 1/2) (hC : 0 < C) (hκ : 3*(1/2-α) ≤ κ)
    (hu : ∀ᶠ x : ℝ in atTop, |primeError (d : ℕ) 18480 x| ≤ C * x ^ (-α)) :
    Good κ d := by
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hu
  let s : ℝ := 1/2-α
  have hs : 0 < s := by dsimp [s]; linarith
  refine ⟨hd, C^2/(2*s), by positivity, fun B => ?_⟩
  let Y := max (max B 2) B₀
  have hY := le_max_left (max B 2) B₀
  have hY2 : (2:ℝ) ≤ Y := (le_max_right B 2).trans hY
  have hupper (x : ℝ) (hx : x ∈ Icc Y (Y^(3/2:ℝ))) :
      primeError (d:ℕ) 18480 x ≤ C*x^(s-1/2) := by
    rw [show s-1/2 = -α by dsimp [s]; linarith]
    exact (le_abs_self _).trans (hB₀ x ((le_max_right _ _).trans hx.1))
  obtain ⟨h₁,h₂⟩ := energy_upper_of_pointwise_premise_complete_window d hd Y s C hY2 hs hC.le hupper
  exact ⟨Y, hY, (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
      (by dsimp [s]; linarith : 3*s ≤ κ)) (by positivity))⟩

/-- The factor C² stays in the energy amplitude, so κ = 9/8 is included. -/
theorem good_of_eighth_bound (d : Nat.Primes) (hd : AllowedPrime d)
    {C κ : ℝ} (hC : 0 < C) (hκ : 9/8 ≤ κ)
    (hu : ∀ᶠ x : ℝ in atTop, |primeError (d : ℕ) 18480 x| ≤ C * x ^ (-(1:ℝ)/8)) :
    Good κ d :=
  good_of_fixed_power_bound d hd (α := 1/8) (by norm_num) hC (by linarith)
    (by simpa only [neg_div] using hu)

/-- Population and selected-prime conclusions in the range supplied by the
fixed-conductor explicit formula, with d chosen before its error threshold. -/
theorem populations_of_fixed_power_bound {α : ℝ} (hα : α < 1/2)
    (upper : ∀ d : Nat.Primes, AllowedPrime d → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, |primeError (d:ℕ) 18480 x| ≤ C * x ^ (-α)) :
    (∀ κ : ℝ, 3*(1/2-α) ≤ κ → CountRich {d | Good κ d}) ∧
    (∀ β T : ℝ, 1-α < β → β < 1 → 0 ≤ T → ∃ d : Nat.Primes,
      AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d:ℕ) 18480 x ≤ x ^ (β-1)) := by
  constructor
  · intro κ hκ
    apply m26_countRich_mono (A := {d | AllowedPrime d}) _ m26_allowed_countRich
    intro d hd
    obtain ⟨C,hC,hu⟩ := upper d hd
    exact good_of_fixed_power_bound d hd hα hC hκ hu
  · intro β T hβ _ hT
    obtain ⟨d,hd,havoid⟩ := countRich_twist_selection {d | AllowedPrime d} β T
      (fun _ hd => hd) m26_allowed_countRich (by linarith) hT
    obtain ⟨C,_,hu⟩ := upper d hd
    obtain ⟨B,hB⟩ := eventual_strict_power_gap (β-1) (-α) C (by linarith)
    refine ⟨d,hd,havoid,?_⟩
    filter_upwards [hu,eventually_ge_atTop B] with x hx hxB
    exact ((le_abs_self _).trans hx).trans (hB x hxB).le

/-- Population and selected-prime conclusions in the range supplied by the
fixed-conductor explicit formula, with d chosen before its error threshold. -/
theorem populations_of_eighth_bound
    (upper : ∀ d : Nat.Primes, AllowedPrime d → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, |primeError (d:ℕ) 18480 x| ≤ C * x ^ (-(1:ℝ)/8)) :
    (∀ κ : ℝ, 9/8 ≤ κ → CountRich {d | Good κ d}) ∧
    (∀ β T : ℝ, 7/8 < β → β < 1 → 0 ≤ T → ∃ d : Nat.Primes,
      AllowedPrime d ∧ TwistsAvoid d β T ∧
      ∀ᶠ x : ℝ in atTop, primeError (d:ℕ) 18480 x ≤ x ^ (β-1)) := by
  have h := populations_of_fixed_power_bound (α := 1/8) (by norm_num) (by simpa only [neg_div] using upper)
  norm_num at h ⊢
  exact h

end Zeta23Arithmetic.Research.Step4Compression.Continuation
