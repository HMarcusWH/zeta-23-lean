import Mathlib

noncomputable section
open scoped BigOperators
namespace Step4PR333Expected.SignedFinite

def OpposedProduct : Prop :=
  ∀ e o : ℝ, 4 * max e 0 * max (-o) 0 =
    max ((max (e-o) 0)^2-(e+o)^2) 0

def PositivePartLipschitz : Prop :=
  ∀ x y : ℝ, |max x 0-max y 0| ≤ |x-y|

def RemovalCost : Prop :=
  ∀ (f r g N : ℝ), r=f-g → |f|≤N → |r|≤N →
    |(max f 0)^2-(max r 0)^2|≤2*N*|g|

def SurvivorBudget : Prop :=
  ∀ (s : Finset ℕ) (w f r g D N : ℕ → ℝ),
    (∀ i ∈ s, 0≤w i) →
    (∀ i ∈ s, r i=f i-g i) →
    (∀ i ∈ s, |f i|≤N i) →
    (∀ i ∈ s, |r i|≤N i) →
    (∑ i ∈ s,w i*(max (f i) 0)^2) ≤
      (∑ i ∈ s,w i*max ((max (r i) 0)^2-(D i)^2) 0) +
      (∑ i ∈ s,w i*(D i)^2) +
      ∑ i ∈ s,2*w i*N i*|g i|

def GcdPartition : Prop :=
  ∀ (s : Finset ℕ) (N : ℕ) (f : ℕ→ℝ),
    (∀ n ∈ s, 0<n ∧ n≤N) →
    (∑ d ∈ Finset.range (N+1),
      ∑ n ∈ s, ∑ m ∈ s, if Nat.gcd n m=d then f n*f m else 0) =
      (∑ n ∈ s,f n)^2

def RoughProduct : Prop :=
  ∀ y m n : ℕ,
    (∀ p : ℕ, p.Prime → p ∣ m*n → y<p) ↔
      (∀ p : ℕ, p.Prime → p ∣ m → y<p) ∧
      (∀ p : ℕ, p.Prime → p ∣ n → y<p)

def DivisorExpansion : Prop :=
  ∀ (s : Finset ℕ) (z : ℝ),
    z^s.card = ∑ t ∈ s.powerset,(z-1)^t.card

def PartitionCountSquare : Prop :=
  ∀ (s : Finset ℕ) (a : ℕ→ℝ), (∀ i ∈ s, 0≤a i) →
    (∑ i ∈ s,(a i)^2) ≤ (∑ i ∈ s,a i)^2

def HarmonicLog : Prop :=
  ∀ K : ℕ, 1≤K → (∑ k ∈ Finset.Icc 2 K,(1:ℝ)/k)≤Real.log K

end Step4PR333Expected.SignedFinite
