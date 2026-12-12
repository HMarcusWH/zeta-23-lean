import Zeta23Arithmetic.Research.Step4Compression.S3.ProjectionDefinitions

noncomputable section
open Real Matrix Module Finset
open scoped Matrix ComplexOrder BigOperators
open Zeta23Arithmetic.Research.Step4Compression.S3
namespace Step4PR333Expected.GreedyGeometry
universe u

def Greedy : Prop :=
  ∀ (d : ℕ) (I : Type u) [Fintype I] [Nonempty I] [DecidableEq I]
    (R : I→Submodule ℂ (Fin d→ℂ)) (P : I→Matrix (Fin d) (Fin d) ℂ)
    (H : Submodule ℂ (Fin d→ℂ)) (S : Matrix (Fin d) (Fin d) ℂ)
    (μ r ε : ℝ),
    (∀ i, IsRangeProjection (P i) (R i)) →
    IsRangeProjection S H → 0<μ → μ ≤ 1 → 0 ≤ r → 0<ε → ε<1 →
    (averageProjection P-μ • S).PosSemidef →
    (d:ℝ)-r ≤ finrank ℂ H →
    ∃ t : Finset I, t.card ≤ Nat.ceil (log (1/ε)/μ) ∧
      (d:ℝ)-r-ε*d ≤ finrank ℂ (spanRanges R t)

def FewTranslates : Prop :=
  ∀ (d c : ℕ) (I : Type u) [Fintype I] [Nonempty I] [DecidableEq I]
    (T : I→Matrix (Fin d) (Fin c) ℂ)
    (P : I→Matrix (Fin d) (Fin d) ℂ)
    (H : Submodule ℂ (Fin d→ℂ)) (S : Matrix (Fin d) (Fin d) ℂ) (b : ℝ),
    0<d → 0<c → 1000 ≤ b →
    (∀ i,IsRangeProjection (P i) (LinearMap.range (T i).mulVecLin)) →
    IsRangeProjection S H →
    (averageProjection P-((c:ℝ)/(4*d)) • S).PosSemidef →
    (1-2/b^2)*(d:ℝ) ≤ finrank ℂ H →
    ∃ t : Finset I, (t.card:ℝ)*c ≤ 5*d*log (1+b^2) ∧
      (1-4/b^2)*(d:ℝ) ≤ finrank ℂ (spanRanges (fun i=>LinearMap.range (T i).mulVecLin) t)

end Step4PR333Expected.GreedyGeometry
