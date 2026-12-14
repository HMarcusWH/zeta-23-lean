import Zeta23Arithmetic.Research.Step4Compression.Common.EndgameDefinitions

/-! Provisional statement-only challenge. Transcribed from the M24 candidate declaration
headers, without importing those proof bodies. Not an independently reviewed type,
not an elaborated digest, and not proof authority. -/
noncomputable section
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm LinearMap
open Zeta23Arithmetic.Research.Step4Compression.Common
namespace Step4PR333Expected.ContinuationM24Short

def ShortNormalizationAttributed : Prop :=
  ∀ {P} (D : Data P),
    ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + D.logB * D.budget)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.IndexLe y (#t * finrank ℂ D.Column * D.budget)

def ExactShortAttributedOfEnough : Prop :=
  ∀ (P : Parameters) (D : Data P)
    (henough : ExactEnough D),
    ExactShort D

end Step4PR333Expected.ContinuationM24Short
