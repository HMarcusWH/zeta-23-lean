import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M32OrderedProduct

/-! Standalone M32 finite-product, scalar-price, and operator norm contracts. -/

namespace Step4PR333Expected.M32Vacuum

open Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped BigOperators

universe u

def ComplementProduct : Prop :=
  ∀ (Labels : Type u) (support : Finset Labels) (weight : Labels → ℝ),
    (∀ i ∈ support, 0 ≤ weight i ∧ weight i ≤ 1) →
    1 - (∑ i ∈ support, weight i) ≤ ∏ i ∈ support, (1 - weight i)

def InverseProductTail : Prop :=
  ∀ (total product : ℝ), 0 ≤ total → total ≤ 1 / 2 →
    1 - total ≤ product → product⁻¹ - 1 ≤ 2 * total

def GlobalVacuumPrice : Prop :=
  ∀ (rank length count index total product : ℝ),
    1 ≤ rank → 1 ≤ length → length ≤ rank → 0 ≤ count → count ≤ rank ^ 3 →
    800 * rank ^ 4 ≤ index → 0 ≤ total → total ≤ 2 * count / index →
    1 - total ≤ product → product⁻¹ - 1 ≤ 1 / (200 * length)

def OneSubPower : Prop :=
  ∀ (terms : ℕ) (error : ℝ), 0 ≤ error → error ≤ 1 →
    1 - (terms : ℝ) * error ≤ (1 - error) ^ terms

def ChainConditionRatio : Prop :=
  ∀ (terms : ℕ) (error : ℝ), 0 ≤ error → error ≤ 1 → (terms : ℝ) * error ≤ 1 / 200 →
    (199 / 200 : ℝ) ≤ (1 - error) ^ terms ∧ (1 + error) ^ terms ≤ (200 / 199 : ℝ) ∧
    (1 + error) ^ terms / (1 - error) ^ terms ≤ (200 / 199 : ℝ) ^ 2 ∧
    (200 / 199 : ℝ) ^ 2 < 2

def NearIdentityNorm : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] (map : V →ₗ[ℂ] V) (error : ℝ),
    (∀ v, ‖map v - v‖ ≤ error * ‖v‖) →
    ∀ v, (1 - error) * ‖v‖ ≤ ‖map v‖ ∧ ‖map v‖ ≤ (1 + error) * ‖v‖

def OrderedProductNorm : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (steps : ℕ → V →ₗ[ℂ] V) (error : ℝ), 0 ≤ error → error ≤ 1 →
    (∀ i v, (1 - error) * ‖v‖ ≤ ‖steps i v‖ ∧ ‖steps i v‖ ≤ (1 + error) * ‖v‖) →
    ∀ (terms : ℕ) (v : V),
      (1 - error) ^ terms * ‖v‖ ≤ ‖m32OrderedProduct steps terms v‖ ∧
      ‖m32OrderedProduct steps terms v‖ ≤ (1 + error) ^ terms * ‖v‖

end Step4PR333Expected.M32Vacuum
