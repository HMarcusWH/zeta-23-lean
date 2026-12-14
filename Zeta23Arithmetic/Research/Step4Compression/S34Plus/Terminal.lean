import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48SelectedPrefix
import Zeta23Arithmetic.Research.Step4Compression.S34Plus.IndependentSupplier

namespace Zeta23Arithmetic.Research.Step4Compression.S34Plus
open Zeta23.Step4Compression.Weighted
open Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- A construction of the normalization on every arithmetic datum now suffices
for the exact route with its stated coarse bound. -/
theorem riemannHypothesis_s34plus_joint_covolume_of_normalization
    (hN : ∀ (P : Parameters) (D : Data P), Nonempty (M48Normalization D)) : RiemannHypothesis :=
  rh_of_principal_upper_family (principal_upper_family_of_parameter_upper
    (fun P _ h0 h1 => prime_error_via_joint_covolume_of_short
      (short_family_covolume_of_normalization hN) P ⟨h0,h1⟩))

/-- S34P.04 and both downstream deductions need an affordable choice of
one near-spanning family per datum, with its own local price. -/
theorem riemannHypothesis_s34plus_joint_covolume_of_selected_index
    (hs : M48SelectedIndexSupply) : RiemannHypothesis := by
  have short : short_family_covolume_independent_target := by
    intro P D
    obtain ⟨w,δ,hfit,hindex⟩ := hs P D
    exact m48_exact_short_of_selected_index D w hfit hindex
  exact rh_of_principal_upper_family (principal_upper_family_of_parameter_upper
    (fun P _ h0 h1 => prime_error_via_joint_covolume_of_short short P ⟨h0,h1⟩))

/-- The exact route retains its original coarse bound. The hybrid instantiation
uses the marked-prime and level-prime arithmetic in its short family. -/
theorem riemannHypothesis_s34plus_joint_covolume_hybrid : RiemannHypothesis :=
  rh_of_principal_upper_family (principal_upper_family_of_parameter_upper
    (fun P _ h0 h1 => prime_error_via_joint_covolume_hybrid P ⟨h0,h1⟩))

/-- The aggregate route consumes the actual pair of estimates on one selected
family with its own local and ordinary costs. -/
theorem riemannHypothesis_s34plus_joint_covolume_aggregate : RiemannHypothesis :=
  rh_of_principal_upper_family (principal_upper_family_of_parameter_upper
    (fun P _ h0 h1 => prime_error_via_joint_covolume_aggregate P ⟨h0,h1⟩))

end Zeta23Arithmetic.Research.Step4Compression.S34Plus
