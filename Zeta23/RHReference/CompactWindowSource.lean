import Zeta23Arithmetic.NativePrincipal
import Zeta23.RHReference.Perron.LiteralPerronFixedStripTransfer
import Zeta23.RHReference.CompactWindowTransfer

/-!
# Compact arithmetic and Perron supply the native complete windows

This supplier reuses the attributed compact arithmetic and the fixed-strip
Perron transfer from the checked strict literal-ramp route. It first excludes
zeros to the right of one fixed line, then obtains an eventual estimate for
the literal source. It is therefore distinct from the original arithmetic's
pre-zero-exclusion window construction.

No previously proved RH or GRH theorem is used. The new consumers receive the
same coefficient-one, complete-real-window contract as the original supplier.
-/

set_option autoImplicit false

noncomputable section

open Filter
open Zeta23.OPICARound6.PrimeDeficit

namespace Zeta23.RHReference

/-- The checked compact fixed-strip argument supplies an eventual literal
upper bound at every positive tolerance, with its fixed amplitude absorbed
before the threshold is selected. -/
theorem compact_literal_eventual_upper {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, literalG x ≤ x ^ (1 / 2 + t) := by
  let u : ℝ := min (t / 2) (1 / 4)
  have hu : 0 < u := lt_min (by positivity) (by norm_num)
  have hu₁ : u < 1 / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hut : u < t :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hzero (s : ℂ) (hs : 1 / 2 + u / 2 < s.re) (hs₁ : s ≠ 1) :
      riemannZeta s ≠ 0 := by
    intro hz
    exact (not_le_of_gt hs) (Zeta23Arithmetic.Principal.principal_fixed_strip
      (by linarith : 1 / 2 < (1 / 2 + u / 2 : ℝ))
      (by linarith : (1 / 2 + u / 2 : ℝ) < 1) s hs₁ hz)
  obtain ⟨A, _hA, hupper⟩ := literalRamp_fixed_gap_transfer hu hu₁ hzero
  have hliteral : ∀ᶠ x : ℝ in atTop, literalG x ≤ A * x ^ (1 / 2 + u) := by
    simpa only [literalG] using hupper
  exact eventual_literal_upper_one_of_eventual_upper hut hliteral

/-- The compact/Perron supplier for complete literal windows at arbitrarily
late scales. This theorem is a new composition, not the original supplier. -/
theorem compact_literal_windows : DirectArithmeticWindowSupply := by
  intro t ht
  exact cofinal_literal_windows_of_eventual_upper_one (compact_literal_eventual_upper ht)

end Zeta23.RHReference

#print axioms Zeta23.RHReference.compact_literal_eventual_upper
#print axioms Zeta23.RHReference.compact_literal_windows
