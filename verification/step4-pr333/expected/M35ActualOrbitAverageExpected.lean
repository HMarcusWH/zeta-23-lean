import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35ActualOrbitDefs

/-! Expected statements for the actual mean in the archived M35 source. -/
open Module Finset Submodule
open scoped InnerProductSpace BigOperators
open scoped Fint

namespace Step4PR333Expected.M35ActualOrbitAverage

def MeanCommutes : Prop := ∀ {P} (D : Data P) (s : D.G),
  D.m35PhysicalMean * D.m35PhysicalRep s = D.m35PhysicalRep s * D.m35PhysicalMean

def MeanSymmetric : Prop := ∀ {P} (D : Data P), D.m35PhysicalMean.IsSymmetric

def LiteralMeanEnergy : Prop := ∀ {P} (D : Data P) (x : D.m35LiftedRows),
  (⟪D.m35PhysicalMean x, x⟫_ℂ).re =
    (∑ s : D.G, ‖(((D.projectedPoincare s).range).map D.m35LiftMap).starProjection x‖ ^ 2) /
    (Fintype.card D.G : ℝ)

def ActualEigenspaceSplits : Prop := ∀ {P} (D : Data P) (a : ℂ),
  ∃ S : Finset (Submodule ℂ D.m35LiftedRows),
    (∀ F ∈ S, F ≠ ⊥ ∧ (∀ s x, x ∈ F → D.m35PhysicalRep s x ∈ F) ∧
      ∀ J : Submodule ℂ D.m35LiftedRows,
        J ≤ F → (∀ s x, x ∈ J → D.m35PhysicalRep s x ∈ J) → J = ⊥ ∨ J = F) ∧
    (∀ F ∈ S, ∀ J ∈ S, F ≠ J → F ≤ Jᗮ) ∧ (⨆ F ∈ S, F) = D.m35PhysicalMean.eigenspace a

end Step4PR333Expected.M35ActualOrbitAverage
