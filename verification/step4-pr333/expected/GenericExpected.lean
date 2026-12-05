import Zeta23.Step4Compression.Common.Definitions

/-! Independent expected statements. This file must elaborate without any
candidate proof module, and is frozen in the first source commit. -/
namespace Step4PR333Expected.Generic
open Zeta23.Step4Compression.Common Filter
open scoped BigOperators Topology
universe u

def S103Select : Prop :=
  ∀ G B : Set Nat.Primes, CountRich G → PowerSavingCount B → ∃ d ∈ G, d ∉ B

def S402 : Prop :=
  ∀ n d k H L V δ K J mr : ℝ, 0 ≤ n → 0 ≤ d → 0 ≤ k →
    n + k = d → d * (H - 2 * L) ≤ V + 2 * δ + k * K + J →
    V ≤ n * (H - mr + L) →
    n * mr ≤ (2 * d + n) * L + 2 * δ + J + k * (K - H)

def S403 : Prop :=
  ∀ n mr J B : ℝ, 0 < n → n * mr ≤ J → J ≤ n * B → mr ≤ B

def S4Q06 : Prop :=
  ∀ n d k H L V δ Q g mr : ℝ, n + k = d →
    d * (H - 2 * L) ≤ V + 2 * δ + Q + k * g →
    V ≤ n * (H - mr + L) →
    n * mr ≤ (2 * d + n) * L + 2 * δ + Q + k * g - k * H

def S3406 : Prop :=
  ∀ n d k H L δ K J B : ℝ, n + k = d → 0 < n →
    ((2 * d + n) * L + 2 * δ + J + k * (K - H) ≤ n * B ↔
      k * (B + K - H - L) + 2 * δ + J ≤ d * (B - 3 * L))

def S3407 : Prop :=
  ∀ n d k H L δ Q g B : ℝ, n + k = d → 0 < n →
    ((2 * d + n) * L + 2 * δ + Q + k * g - k * H ≤ n * B ↔
      k * (B - H - L) + Q + k * g + 2 * δ ≤ d * (B - 3 * L))

def S3402 : Prop :=
  ∀ n d k kmax H L δ K J B : ℝ, n + k = d → 0 < n →
    0 ≤ k → k ≤ kmax →
    kmax * max (B + K - H - L) 0 + 2 * δ + J ≤ d * (B - 3 * L) →
    (2 * d + n) * L + 2 * δ + J + k * (K - H) ≤ n * B

def S34P01 : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (n : ℕ) (y : Fin n → W), LinearIndependent ℂ y → 0 < n → 0 < Module.finrank ℂ W

def S34P02a : Prop :=
  ∀ n d k H L V δ Q g J mr : ℝ, n + k = d →
    V + 2 * δ ≤ n * (H - mr + L) + J →
    d * (H - 2 * L) ≤ V + 2 * δ + Q + k * g →
    n * mr ≤ (2 * d + n) * L + J + Q + k * g - k * H

def S34P02b : Prop :=
  ∀ n d k H L V δ J mr : ℝ, n + k = d →
    V + 2 * δ ≤ n * (H - mr + L) + J →
    d * (H - 3 * L) ≤ V + 2 * δ →
    n * mr ≤ (3 * d + n) * L + J - k * H

def S34P07 : Prop :=
  ∀ n mr J B : ℝ, 0 < n → n * mr ≤ J → J ≤ n * B → mr ≤ B

def S34S01 : Prop :=
  ∀ n mr J B x σ : ℝ, 0 < n → 1 ≤ x → 0 ≤ σ →
    n * mr ≤ J → J ≤ n * (B * x ^ σ) → mr ≤ B * x ^ σ

def S5P02 : Prop :=
  ∀ (a v : ℕ → ℝ) (n : ℕ) (B : ℝ), 0 ≤ B → 0 ≤ v n →
    (∀ i < n, v (i + 1) ≤ v i) →
    (∀ k ≤ n + 1, |«prefix» a k| ≤ B) →
    ((∑ i ∈ Finset.range (n + 1), a i * v i) =
      «prefix» a (n + 1) * v n +
        ∑ i ∈ Finset.range n, «prefix» a (i + 1) * (v i - v (i + 1))) ∧
    |∑ i ∈ Finset.range (n + 1), a i * v i| ≤ B * v 0

def S506bPointwise : Prop :=
  ∀ d e ε : ℝ, 0 ≤ d → 0 ≤ e → 0 ≤ ε → |d - e| ≤ ε →
    |Real.log (1 + d) - Real.log (1 + e)| ≤ Real.log (1 + ε)

def S506bRate : Prop :=
  ∀ (D D' E : ℝ → ℝ) (a : ℝ),
    (∀ᶠ T in atTop, 0 ≤ D T ∧ 0 ≤ D' T ∧ 0 ≤ E T ∧ |D T - D' T| ≤ E T) →
    Tendsto (logRate D) atTop (𝓝 a) →
    Tendsto (logRate E) atTop (𝓝 0) →
    Tendsto (logRate D') atTop (𝓝 a)

end Step4PR333Expected.Generic
