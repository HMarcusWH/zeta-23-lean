import Zeta23.Step4Compression.Native.S5.Targets
import Zeta23.OPICAFollowup.NativeSourceFamily

noncomputable section
open Real MeasureTheory
open Zeta23.Step4Compression.Native.S5 Zeta23.OPICAFollowup
namespace Step4PR333Expected.GreenInverse

def S501e : Prop :=
  ∀ (j : ℕ) (f : ℝ→ℝ), 1≤j → ContDiff ℝ ⊤ f →
    HasCompactSupport f → ∀ t : ℝ,
      Integrable (fun u=>green j (t-u)*((sourceDifferential^[j]) f) u) ∧
      (∫ u : ℝ,green j (t-u)*((sourceDifferential^[j]) f) u)=f t

end Step4PR333Expected.GreenInverse
