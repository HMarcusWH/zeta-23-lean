import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

noncomputable section
open Matrix Module
open scoped Matrix ComplexOrder BigOperators
open Zeta23Arithmetic.Research.Step4Compression.S3
namespace Step4PR333Expected.Projection
universe u

def Average : Prop :=
  ∀ (d c : ℕ) (I : Type u) [Fintype I] [Nonempty I]
    (T : I → Matrix (Fin d) (Fin c) ℂ)
    (P : I → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, IsRangeProjection (P i) (LinearMap.range (T i).mulVecLin)) →
    let C := averageProjection P
    C.IsHermitian ∧ C.PosSemidef ∧ (1-C).PosSemidef ∧
      C.trace.re=(∑ i, ((T i).rank:ℝ))/(Fintype.card I:ℝ)

def RankGain : Prop :=
  ∀ (d : ℕ) (F R : Submodule ℂ (Fin d → ℂ))
    (Q P : Matrix (Fin d) (Fin d) ℂ),
    IsRangeProjection Q F → IsRangeProjection P R →
    ((finrank ℂ ↥(F⊔R):ℕ):ℝ) - (finrank ℂ F:ℝ) ≥
      ((1-Q)*P).trace.re

def GainExists : Prop :=
  ∀ (d : ℕ) (I : Type u) [Fintype I] [Nonempty I]
    (R : I → Submodule ℂ (Fin d → ℂ))
    (P : I → Matrix (Fin d) (Fin d) ℂ)
    (F H : Submodule ℂ (Fin d → ℂ)) (Q S : Matrix (Fin d) (Fin d) ℂ) (μ : ℝ),
    (∀ i, IsRangeProjection (P i) (R i)) →
    IsRangeProjection Q F → IsRangeProjection S H → 0<μ →
    (averageProjection P - μ • S).PosSemidef →
    finrank ℂ F < finrank ℂ H →
    ∃ i : I, μ*((finrank ℂ H:ℝ)-(finrank ℂ F:ℝ)) ≤
      (finrank ℂ ↥(F⊔R i):ℝ)-(finrank ℂ F:ℝ) ∧ ¬R i≤F

/-- Combinatorial selection core. All source projection-to-gain deductions
remain a separate condition. No rank-growth assertion for arbitrary maps. -/
def GreedyCore : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (r : Finset I → ℕ)
    (D H q : ℕ) (μ : ℝ),
    0<μ → μ≤1 → H≤D → (∀ t, r t≤D) →
    (∀ t, r t<H → ∃ i∉t,
      μ*((H:ℝ)-r t) ≤ (r (insert i t):ℝ)-r t) →
    ∃ t : Finset I, t.card≤q ∧
      (H:ℝ)-r t ≤ (D:ℝ)*(1-μ)^q

def TailCount : Prop :=
  ∀ (I : Type u) [Fintype I] (n : I → ℕ) (bad : I → ℕ)
    (mult : I → ℕ) (d : ℕ) (b : ℝ),
    (∀ i, bad i≤n i) → (∑ i,mult i*n i)=d →
    (∑ i,(mult i:ℝ)*bad i)≤2*(d:ℝ)/b^2 →
    (1-2/b^2)*(d:ℝ)≤∑ i,(mult i:ℝ)*(n i-bad i)

end Step4PR333Expected.Projection
