import Zeta23.Step4Compression.Native.S5.LongRateComplete
import Zeta23.Step4Compression.Native.S5Prefix.ConditionalClosure

noncomputable section
open Zeta23.Step4Compression.Native.S5
namespace Zeta23.Step4Compression.Native.S5Prefix

theorem rh_of_cofinal_prefix_quad_contraction (j : ℕ) (θ : ℝ)
    (hj : 1≤j) (hθ0 : 0≤θ) (hθ1 : θ<1)
    (hQ : quadContraction j θ) : RiemannHypothesis :=
  rh_of_cofinal_prefix_quad_contraction_of_rate j θ hj hθ0 hθ1
    (long_mobius_quotient_exact_rate j hj) hQ

end Zeta23.Step4Compression.Native.S5Prefix
