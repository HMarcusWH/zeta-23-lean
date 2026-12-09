import Zeta23Arithmetic.New.Exchange.GridMove
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55TraceDefinitions

/-!
Supplemental literal expectations authored for the 9 December integration.
These are not historically predating freezes.  Neither candidate module
M55ExplicitClearing nor M55ActualInvariants is imported.  The common clearing
integer is expanded independently, and its quantifier stays before all twists,
local fields and input pairs in LocalInvariantSupply.
-/

noncomputable section
open Fintype Function Matrix MeasureTheory Real Space Submodule Data Parameters
open scoped BigOperators Pointwise

namespace Step4PR333IntegrationExpected.M55Actual

def Nonzero : Prop :=
  ∀ {P : Parameters} (D : Data P),
    (D.gProd ^ D.b₁) ^ (2 * D.f * ((2 * D.n D.m) * (2 * D.n D.m))) *
      ((D.gProd ^ D.b₁) * P.d) ^ (D.b₁ * D.r ^ 4) ≠ 0

def Divides : Prop :=
  ∀ {P : Parameters} (D : Data P) (z : Bool) {j : ℕ} (_hj : j < D.m),
    (D.gProd ^ D.b₁) ^
        (2 * D.f * card (D.EndIndex z (j + 1) × D.EndIndex z j)) *
      ((D.gProd ^ D.b₁) * P.d) ^
        boxes (D.endWeightData z).1 (card (D.EndIndex z (j + 1))) ∣
      (D.gProd ^ D.b₁) ^ (2 * D.f * ((2 * D.n D.m) * (2 * D.n D.m))) *
        ((D.gProd ^ D.b₁) * P.d) ^ (D.b₁ * D.r ^ 4)

def LocalInvariantSupply : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ) ≤ exp (D.x ^ 99 * D.b ^ 2) ∧
      ∀ {ϑ : D.MFoldTwist} {y : ∀ z : Bool, D.GridForm z 0 D.m}
        {p : ℕ} [Fact p.Prime] [PadicPlace p],
        p.Coprime ϑ.levelNorm →
        (∀ z g, weylGauge _ (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) →
        ∃ S : D.M55StagePredicate, D.M55Invariant ϑ y S ∧
          ∀ {g v' v}, S false D.m g v' → S true D.m (endBlockPoint ϑ g) v →
            ‖ιₚ ((N : ℂ) * D.endPairing v' v)‖ ≤ 1

end Step4PR333IntegrationExpected.M55Actual
