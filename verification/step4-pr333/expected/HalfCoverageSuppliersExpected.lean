import Zeta23Arithmetic.Research.Step4Compression.Continuation.M28CoverageDefinitions
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M50TaggedRatesData
import Zeta23Arithmetic.Research.Step4Compression.S4.Targets
import Zeta23Arithmetic.Research.Step4Compression.S4Q.Targets
import Zeta23Arithmetic.Research.Step4Compression.S34.Targets
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.Targets

open Parameters Zeta23Arithmetic.Research.Step4Compression
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.HalfCoverageSuppliers

def Half : Prop := ∀ {P : Parameters} (D : Data P), StrongHalfCoverage D

def Targets : Prop :=
  S4.heightLe_volume_rows_defect_priced_target ∧ S4.defect_budget_admissible_scales_target ∧
  S4Q.data_integral_quotient_completion_target ∧ S4Q.quotient_budget_admissible_scales_target ∧
  S34.data_joint_coverage_quotient_supplier_target ∧ S34.data_joint_coverage_defect_supplier_target ∧
  S34Plus.long_forms_independent_selected_quotient_target ∧ S34Plus.joint_aggregate_supply_target

def FromTagged : Prop := M50TaggedSupply → Targets

end Step4PR333Expected.HalfCoverageSuppliers
