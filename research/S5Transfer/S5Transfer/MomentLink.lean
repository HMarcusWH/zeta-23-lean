import S5Transfer.Moments
import Zeta23.Statement.SeamClosed
import Zeta23.WeilEF.ZeroSummability

/-!
The moment series uses the same strip, multiplicity and frequency as the
existing Weil explicit formula. The local summability proof is unconditional.
The expansion and the critical-line statement remain explicit inputs.
-/

namespace Zeta23.Step4Compression.Native.S5.Moments
open Filter

theorem zeroWeight_summable : Summable zeroWeight :=
  Zeta23.WeilEF.zero_sum_inv_sq Zeta23.zetaSeam

theorem native_eventual_bound (rh : RiemannHypothesis) (h : Expansion)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ finalBlock N,
      |moment N j| ≤ (horizon N : ℝ) ^ (1/2 + ε) :=
  eventual_bound rh zeroWeight_summable h ε hε

theorem native_equation10_of_expansion (rh : RiemannHypothesis) (h : Expansion) :
    Equation10 :=
  equation10_of_expansion rh zeroWeight_summable h

end Zeta23.Step4Compression.Native.S5.Moments
