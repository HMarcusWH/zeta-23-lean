import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35IsotypicReceiverDefs
import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

/-! Frozen trace and strict threshold statements for the finite M35 blocks.
Hypotheses refer to the indexed orbits and individual copy labels. -/

open Matrix Module Finset Submodule
open scoped InnerProductSpace Matrix BigOperators ComplexOrder

namespace Step4PR333Expected.M35BlockTrace

open Zeta23Arithmetic.Research.Step4Compression.Continuation
open Zeta23Arithmetic.Research.Step4Compression.S3

def InvariantTrace : Prop :=
  ∀ {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (Q U : G → Matrix (Fin d) (Fin d) ℂ) (mask : Matrix (Fin d) (Fin d) ℂ),
    (∀ g, Q g = U g * Q 1 * (U g)ᴴ) →
    (∀ g, (U g)ᴴ * mask * U g = mask) →
      (mask * averageProjection Q).trace = (mask * Q 1).trace

def MaskTrace : Prop :=
  ∀ {d : ℕ} (mask : Finset (Fin d)) (A : Matrix (Fin d) (Fin d) ℂ),
    (Matrix.diagonal (fun j => if j ∈ mask then (1 : ℂ) else 0) * A).trace = ∑ j ∈ mask, A j j

def SeparatedRayleighDimension : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (high low : Submodule ℂ W) (energy : W → ℝ) (lo hi : ℝ), lo < hi →
    (∀ x ∈ high, hi * ‖x‖ ^ 2 ≤ energy x) →
    (∀ x ∈ low, energy x ≤ lo * ‖x‖ ^ 2) →
      finrank ℂ low + finrank ℂ high ≤ finrank ℂ W

def RepeatedCount : Prop :=
  ∀ (r N : ℕ) (d m : Fin r → ℕ) (index : (Σ b : Fin r, Fin (d b) × Fin (m b)) ≃ Fin N)
    (eigen : ∀ b, Fin (m b) → ℝ) (μ : ℝ),
    ((Finset.univ.filter (fun j : Fin N => eigen (index.symm j).1 (index.symm j).2.2 < μ)).card : ℝ) =
      ∑ b, (d b : ℝ) * (Finset.univ.filter (fun i : Fin (m b) => eigen b i < μ)).card

def ThresholdEquivalence : Prop :=
  ∀ (c d dimension eigen : ℝ), 0 < d → 0 < dimension →
    (dimension * eigen < dimension * c / (4 * d) ↔ eigen < c / (4 * d))

def QuarticToQuadratic : Prop :=
  ∀ (b d : ℝ), 1000 ≤ b → 0 ≤ d → 81 * d / b ^ 4 ≤ 2 * d / b ^ 2

def CoordinateSupport : Prop :=
  ∀ {W : Type*} [AddCommGroup W] [Module ℂ W]
    (N : ℕ) (coord : W ≃ₗ[ℂ] (Fin N → ℂ)) (eigen : Fin N → ℝ) (μ : ℝ),
    ∃ low : Submodule ℂ W,
      finrank ℂ low = (Finset.univ.filter (fun j => eigen j < μ)).card ∧
      ∀ x ∈ low, ∀ j, ¬ eigen j < μ → coord x j = 0

def StrictTail : Prop :=
  ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (N : ℕ) (coord : W ≃ₗ[ℂ] (Fin N → ℂ)), finrank ℂ W = N →
    ∀ (eigen : Fin N → ℝ) (energy : W → ℝ) (high : Submodule ℂ W) (lo hi : ℝ), lo < hi →
    (∀ x : W, ∑ j, ‖coord x j‖ ^ 2 = ‖x‖ ^ 2) →
    (∀ x : W, energy x = ∑ j, eigen j * ‖coord x j‖ ^ 2) →
    (∀ x ∈ high, hi * ‖x‖ ^ 2 ≤ energy x) →
      (Finset.univ.filter (fun j => eigen j < lo)).card + finrank ℂ high ≤ N

def CopyTrace : Prop :=
  ∀ {G : Type*} [Group G] [Fintype G] {r N : ℕ} {d m : Fin r → ℕ}
    (index : (Σ b : Fin r, Fin (d b) × Fin (m b)) ≃ Fin N)
    (Q U : G → Matrix (Fin N) (Fin N) ℂ) (eigen : ∀ b, Fin (m b) → ℝ),
    (∀ g, Q g = U g * Q 1 * (U g)ᴴ) →
    (∀ a b : (Σ c : Fin r, Fin (d c) × Fin (m c)),
      averageProjection Q (index a) (index b) = if a = b then (eigen a.1 a.2.2 : ℂ) else 0) →
    ∀ (b : Fin r) (i : Fin (m b)),
    (∀ g, (U g)ᴴ * m35CopyMask index b i * U g = m35CopyMask index b i) →
      ∑ j : Fin (d b), Q 1 (index ⟨b, (j, i)⟩) (index ⟨b, (j, i)⟩) = (d b : ℂ) * (eigen b i : ℂ)

end Step4PR333Expected.M35BlockTrace
