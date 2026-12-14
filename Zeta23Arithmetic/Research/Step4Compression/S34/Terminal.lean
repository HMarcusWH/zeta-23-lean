import Zeta23Arithmetic.Research.Step4Compression.S34.IndependentSupplier

/-! Terminal compositions through the hybrid M48 normalization and M51 selector. -/
open Zeta23.Step4Compression.Weighted
namespace Zeta23Arithmetic.Research.Step4Compression.S34

theorem riemannHypothesis_s34_joint_compression : RiemannHypothesis :=
  rh_of_principal_upper_family principal_weighted_upper_via_joint_compression

theorem riemannHypothesis_s34_joint_compression_defect : RiemannHypothesis :=
  rh_of_principal_upper_family joint_defect_upper_replay

end Zeta23Arithmetic.Research.Step4Compression.S34
