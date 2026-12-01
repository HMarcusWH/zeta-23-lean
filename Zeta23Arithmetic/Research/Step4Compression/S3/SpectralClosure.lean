import Zeta23Arithmetic.Research.Step4Compression.S34.JointCoverage
import Zeta23Arithmetic.Research.Step4Compression.S3.ConditionalClosure

noncomputable section
open Zeta23Arithmetic.Research.Step4Compression.Common
open Zeta23Arithmetic.Research.Step4Compression.S34
namespace Zeta23Arithmetic.Research.Step4Compression.S3

theorem rh_of_projected_coverage_supplier
    (h : ∀ (P : Parameters) (D : Data P),SourceSpectralCoverage D) :
    RiemannHypothesis :=
  rh_of_projected_coverage_supplier_of_enough
    (fun P D=>exact_enough_of_source_spectral_coverage P D (h P D))

end Zeta23Arithmetic.Research.Step4Compression.S3
