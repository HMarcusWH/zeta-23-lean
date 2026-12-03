import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent statement of the scalar interface, manually written from
M49's paper derivation, no candidate import. Unelaborated. -/
namespace M49Expected

def Budget : Prop :=
  ∀ (b ell c d n k q L H δ B : ℝ),
    1000 ≤ b → 0 < d → c ≤ 2*d → 64 ≤ ell → 0 ≤ B → b ≤ L →
    L = ell*B → n+k=d → 0 ≤ k → k*b^4 ≤ 104*d →
    q*c ≤ (80/19:ℝ)*d*ell+c → δ ≤ q*c*B → |H| ≤ b^3 →
    (2*d+n)*L+2*δ+k*(b^3/4-H) ≤ (23/2:ℝ)*n*L

def Cancel : Prop :=
  ∀ (d n k H L mr V δ cost : ℝ), n+k=d → 0<n → V=n*(H-mr+L) →
    d*(H-2*L) ≤ V+2*δ+cost →
    (2*d+n)*L+2*δ+cost-k*H ≤ (23/2:ℝ)*n*L → mr ≤ (23/2:ℝ)*L

end M49Expected
