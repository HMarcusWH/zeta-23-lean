import Zeta23Arithmetic.Research.Step4Compression.Continuation.M35PhysicalEnergyDefs

/-! Frozen actual M35 theta metric and physical energy targets, transcribed
from the archive challenges against the definition-only theta-range interface. -/

open Module Parameters

namespace M35ActualPhysicalExpected

def ThetaInjective : Prop :=
  ∀ {P : Parameters} (D : Data P), Function.Injective (D.Θ 1)

def ActualRowsMetric : Prop :=
  ∀ {P : Parameters} (D : Data P), ∃ t : ℝ, 0 < t ∧ ∀ x : D.rows,
    (198 / 199 : ℝ) * t * ‖x‖ ^ 2 ≤ ‖D.Θ 1 x‖ ^ 2 ∧
    ‖D.Θ 1 x‖ ^ 2 ≤ (200 / 199 : ℝ) * t * ‖x‖ ^ 2

def LiftMapInjective : Prop :=
  ∀ {P : Parameters} (D : Data P), Function.Injective D.m35LiftMap

def LiftedDimension : Prop :=
  ∀ {P : Parameters} (D : Data P), finrank ℂ D.m35LiftedRows = D.rowDim

def LiftedEnergy : Prop :=
  ∀ {P : Parameters} (D : Data P), D.M35PeterssonHalfReceipt → D.M35LiftedEnergyReceipt

end M35ActualPhysicalExpected
