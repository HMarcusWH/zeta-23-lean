import Zeta23Arithmetic.Research.Step4Compression.S34.DefectDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S4.Targets
import Zeta23Arithmetic.Research.Step4Compression.S4Q.Targets
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.Targets
import Zeta23Arithmetic.Research.Step4Compression.S34.Targets

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators
namespace Step4PR333Expected.FullDefect
open Zeta23Arithmetic.Research.Step4Compression.Common Zeta23Arithmetic.Research.Step4Compression.S34

def HeightBridge : Prop :=
  ∀ (P : Parameters) (D : Data P) (n k : ℕ) (y : Fin n → D.rows)
    (V δ K J : ℝ), FullDefectCompletion D n k y V δ K J →
      HeightReceipt D V δ (k*K+J)

def S4C : Prop := Zeta23Arithmetic.Research.Step4Compression.S4.defect_budget_admissible_scales_target → RiemannHypothesis

def S4QC : Prop := Zeta23Arithmetic.Research.Step4Compression.S4Q.quotient_budget_admissible_scales_target → RiemannHypothesis

def S34PC : Prop := Zeta23Arithmetic.Research.Step4Compression.S34Plus.joint_aggregate_supply_target → RiemannHypothesis

def S34DefectC : Prop := data_joint_coverage_defect_supplier_target → RiemannHypothesis

end Step4PR333Expected.FullDefect
