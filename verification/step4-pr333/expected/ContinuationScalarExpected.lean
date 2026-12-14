import Mathlib

namespace Step4PR333Expected.ContinuationScalar

def TranslateBudget : Prop :=
  ∀ c d q ell logBig : ℝ, 0 ≤ d → 64 ≤ ell → c ≤ 2*d →
    q*c ≤ (16/3:ℝ)*d*ell+c → 2*ell ≤ logBig → q*c ≤ 5*d*logBig

def AggregateBudget : Prop :=
  ∀ b ell c d n k q L H δ Q g budget : ℝ,
    1000 ≤ b → 0 < d → c ≤ 2*d → 64 ≤ ell → 1 ≤ L →
    0 ≤ budget → L = ell*budget → n+k=d → 0 ≤ k →
    k*b^4 ≤ 401*d → q*c ≤ (16/3:ℝ)*d*ell+c →
    δ ≤ q*c*budget → |H| ≤ b^3 → Q+k*g ≤ k*(b^3/4) →
    0<n ∧ (2*d+n)*L+2*δ+Q+k*g-k*H ≤ 15*n*L ∧
    (2*d+n)*L+2*δ+Q+k*g-k*H ≤ n*(ell*L)

def OldLongBudget : Prop :=
  ∀ b d n k H L V δ Q g : ℝ, 0 < b → 0 ≤ d → n+k=d →
    (1-4/b^2)*d ≤ n → b ≤ L → Q+k*g ≤ k*(b^3/4) →
    d*(H-2*L) ≤ V+2*δ+Q+k*g → d*(H-3*L) ≤ V+2*δ

def UnitNormalizer : Prop :=
  ∀ β : ℂ, ∃ t : ℂ, t ≠ 0 ∧ t*β = if β=0 then 0 else 1

universe u v w

def HookCancel : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : V →ₗ[K] W) (C : W →ₗ[K] V) (h : K), h ≠ 0 →
    ∀ (u : V) (q : W), (∀ v, C (A v)=h • v) → A u=h • q → u=C q

def Margin : Prop := ∀ b d t : ℝ, 1000 ≤ b → 0 < d → 2*d/b^2 ≤ t →
  Real.sqrt (19*d*t/b^4) + 3*d/b^4 ≤ t/100

def OneSidedTail : Prop :=
  ∀ b c d t x y eta : ℝ, 1000 ≤ b → 0<c → 0<d → 2*d/b^2 ≤ t →
  (c/d)*(t-Real.sqrt (19*d*t/b^4)-3*d/b^4) ≤ x →
  0 ≤ y → y < (c/d)*t/4 → 0 ≤ eta → eta ≤ (12/25:ℝ)*c/b^2 →
  Real.sqrt x ≤ Real.sqrt y+Real.sqrt eta → False

end Step4PR333Expected.ContinuationScalar
