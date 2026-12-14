import Zeta23.Step4Compression.Native.S5.SlowOrderDefinitions
import Zeta23.OPICAFollowup.NativeSourceFamily
import Zeta23.Step4Compression.Native.S5Prefix.Targets

noncomputable section
open Real Set Filter
open scoped Topology
open Zeta23.OPICAFollowup
namespace Step4PR333Expected.SlowOrder
open Zeta23.Step4Compression.Native.S5

def Schedule : Prop :=
  ∃ (M C : ℕ → ℝ),
    (∀ j,1≤j → 0<M j ∧ (∀ t,|sourceOrderFamily j t|≤M j) ∧
      0≤C j ∧ ∃ B : ℝ→ℝ,background j B ∧
        ∀ z≥1,|greenSampling j z-B (log z)|≤C j*(1+log z)*z^(1/2-2*(j:ℝ))) ∧
    Tendsto (sourceSlowOrder M C) atTop atTop ∧
    (∀ᶠ T in atTop,sourceOrderPaid M C (sourceSlowOrder M C T) T) ∧
    Tendsto (fun T=>log (1+longStandard (sourceSlowOrder M C T) (exp T))/T)
      atTop (𝓝 Zeta23.OPICATerminal.displacement)

def Cofactor : Prop :=
  ∀ J : ℝ→ℕ, Tendsto J atTop atTop →
    Tendsto (fun T=>log (1+(exp T)^(standardAlpha (J T))*
      T^(2*(1-standardAlpha (J T))))/T) atTop (𝓝 0)

end Step4PR333Expected.SlowOrder
