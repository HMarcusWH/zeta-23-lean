import Mathlib.Data.Real.Basic

/-!
Independent scalar contract fixture for additive joint-budget receivers.
These definitions state the requested goals and contain no candidate proof imports.
The remainder contract retains the explicit strict positivity needed for cancellation.
-/

namespace Step4PR333Expected.JointBudgetReceivers

def CommonPrice : Prop :=
  ∀ (n d k kmax H L δ K J Q g B : ℝ),
    n + k = d →
    0 ≤ k →
    k ≤ kmax →
    Q + k * g ≤ k * K + J →
    kmax * max (B + K - H - L) 0 + 2 * δ + J ≤ d * (B - 3 * L) →
    ((2 * d + n) * L + 2 * δ + J + k * (K - H) ≤ n * B) ∧
      ((2 * d + n) * L + 2 * δ + Q + k * g - k * H ≤ n * B)

def QuotientRankCap : Prop :=
  ∀ (n d k kmax H L δ Q g B : ℝ),
    n + k = d →
    0 ≤ k →
    k ≤ kmax →
    kmax * max (B + g - H - L) 0 + Q + 2 * δ ≤ d * (B - 3 * L) →
    (2 * d + n) * L + 2 * δ + Q + k * g - k * H ≤ n * B

def PriceEquality : Prop :=
  ∀ (d k H L δ K J Q g B : ℝ),
    Q + k * g = k * K + J →
    ((k * (B + K - H - L) + 2 * δ + J ≤ d * (B - 3 * L)) ↔
      (k * (B - H - L) + Q + k * g + 2 * δ ≤ d * (B - 3 * L)))

def IndexCap : Prop :=
  ∀ (n d k kmax H L δ I K J Q g B : ℝ),
    n + k = d →
    0 ≤ k →
    k ≤ kmax →
    δ ≤ I →
    Q + k * g ≤ k * K + J →
    kmax * max (B + K - H - L) 0 + 2 * I + J ≤ d * (B - 3 * L) →
    ((2 * d + n) * L + 2 * δ + J + k * (K - H) ≤ n * B) ∧
      ((2 * d + n) * L + 2 * δ + Q + k * g - k * H ≤ n * B)

def Remainder : Prop :=
  ∀ (n d k kmax H L V δ I K J Q g B R : ℝ),
    n + k = d →
    0 < n →
    0 ≤ k →
    k ≤ kmax →
    V ≤ n * (H - R + L) →
    d * (H - 2 * L) ≤ V + 2 * δ + Q + k * g →
    δ ≤ I →
    Q + k * g ≤ k * K + J →
    kmax * max (B + K - H - L) 0 + 2 * I + J ≤ d * (B - 3 * L) →
    R ≤ B

end Step4PR333Expected.JointBudgetReceivers
