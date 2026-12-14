import Mathlib

/-! Frozen expected statement sources for M23 scalar mathematics.
Source challenges only; no proof body imports. -/
namespace Step4PR333Expected.ContinuationRank
universe u

def PaidRankGain : Prop :=
  ∀ c d t e x : ℝ, 0<c → 0<d → 0≤t → 0≤e →
    (c/d)*(t-Real.sqrt (19*e*d*t)-2*e*d)≤x →
    (19/20:ℝ)*(c/d)*(t-103*e*d)≤x

def GreedyReal : Prop :=
  ∀ (I : Type u) [DecidableEq I] (rank : Finset I → ℕ) (D H μ : ℝ) (q : ℕ),
    0≤D → H≤D → 0<μ → μ≤1 →
    (∀ t, (rank t:ℝ)<H → ∃ i∉t, μ*(H-rank t)≤(rank (insert i t):ℝ)-rank t) →
    ∃ t : Finset I, t.card≤q ∧ H-rank t≤D*(1-μ)^q

def DirectSelection : Prop :=
  ∀ (I : Type u) [DecidableEq I] (rank : Finset I → ℕ) (b c d : ℝ),
    1000≤b → 0<c → 0<d → (1-6/b^4)*c≤d →
    (∀ t, (rank t:ℝ)<(1-103/b^4)*d → ∃ i∉t,
      (19/20:ℝ)*(c/d)*((1-103/b^4)*d-rank t)≤(rank (insert i t):ℝ)-rank t) →
    ∃ t : Finset I, (t.card:ℝ)*c≤(80/19:ℝ)*d*Real.log b+c ∧
      (1-104/b^4)*d≤rank t

def AggregateTwelve : Prop :=
  ∀ b ell c d n k q L H δ Q g budget : ℝ,
    1000≤b → 0<d → c≤2*d → 64≤ell → 1≤L → 0≤budget → L=ell*budget →
    n+k=d → 0≤k → k*b^4≤104*d → q*c≤(80/19:ℝ)*d*ell+c →
    δ≤q*c*budget → |H|≤b^3 → Q+k*g≤k*(b^3/4) →
    0<n ∧ (2*d+n)*L+2*δ+Q+k*g-k*H≤12*n*L ∧
      (2*d+n)*L+2*δ+Q+k*g-k*H≤n*(ell*L)

end Step4PR333Expected.ContinuationRank
