import Zeta23Arithmetic.Lib.General.LinearAlgebra.Base
import Zeta23.OPICARound6.PrimeFactorPaths.FinitePairKernel

/-! A cross-library plumbing calibration, not a scientific discovery.
The target statement is independently authored. The controller must use one
actual attributed arithmetic theorem and one actual native theorem. -/
open BigOperators
namespace OPICAUnifiedR7.Calibration

def crossLibraryTarget : Prop :=
  ∀ (α : Type) (x : ℝ) (N : ℕ), x ≠ 1 →
    (IsEmpty α ↔ IsVoid α) ∧
    (1 / (1 - x) = (∑ k ∈ Finset.range N, x^k) + x^N / (1 - x))

/-- Deliberately trivial fixture for the provider replacement mechanics. -/
theorem providerOriginal (p : Prop) (hp : p) : p := hp

theorem downstreamOriginal (p : Prop) (hp : p) : p := providerOriginal p hp


theorem crossLibraryDonor (α : Type) (x : ℝ) (N : ℕ) (hx : x ≠ 1) :
    (IsEmpty α ↔ IsVoid α) ∧
    (1 / (1 - x) = (∑ k ∈ Finset.range N, x^k) + x^N / (1 - x)) :=
  And.intro (isEmpty_iff_isVoid α)
    (Zeta23.OPICARound6.PrimeFactorPaths.FinitePairKernel.geometric_remainder x N hx)

theorem crossLibraryProvider (α : Type) (x : ℝ) (N : ℕ) (hx : x ≠ 1) :
    (IsEmpty α ↔ IsVoid α) ∧
    (1 / (1 - x) = (∑ k ∈ Finset.range N, x^k) + x^N / (1 - x)) :=
  crossLibraryDonor α x N hx

theorem crossLibraryDownstream (α : Type) (x : ℝ) (N : ℕ) (hx : x ≠ 1) :
    (IsEmpty α ↔ IsVoid α) ∧
    (1 / (1 - x) = (∑ k ∈ Finset.range N, x^k) + x^N / (1 - x)) :=
  crossLibraryProvider α x N hx

theorem crossLibrarySecond (α : Type) (x : ℝ) (N : ℕ) (hx : x ≠ 1) :
    (IsEmpty α ↔ IsVoid α) ∧
    (1 / (1 - x) = (∑ k ∈ Finset.range N, x^k) + x^N / (1 - x)) :=
  crossLibraryDownstream α x N hx

/-- Distinct downstream statement; its qualified reconstruction must use the
freshly proved provider in the general generation canary. -/
theorem crossLibraryConsequence (α : Type) (x : ℝ) (N : ℕ) (hx : x ≠ 1) :
    ((IsEmpty α ↔ IsVoid α) ∧
    (1 / (1 - x) = (∑ k ∈ Finset.range N, x^k) + x^N / (1 - x))) ∧ True :=
  And.intro (crossLibrarySecond α x N hx) True.intro

end OPICAUnifiedR7.Calibration
