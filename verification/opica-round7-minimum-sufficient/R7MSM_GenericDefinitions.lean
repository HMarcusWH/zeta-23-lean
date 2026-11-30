import Mathlib

noncomputable section
namespace OPICAMSM

def phi (q H : ℝ) : ℝ := if q = 0 then 0 else q * Real.log (1 + H/q)

def gcdBound (p p' a b : ℕ) : ℕ :=
  let g := Nat.gcd a b
  g * p^(b.factorization p - g.factorization p) *
      p'^(a.factorization p' - g.factorization p')

end OPICAMSM
