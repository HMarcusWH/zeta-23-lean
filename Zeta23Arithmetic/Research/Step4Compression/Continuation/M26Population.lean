import Mathlib.NumberTheory.LSeries.PrimesInAP
import Zeta23.Step4Compression.Weighted.S1.MassCounting
import Zeta23.Step4Compression.Weighted.S1.PopulationCounting

/-! Actual allowed-prime population. The standard Dirichlet prime-mass
result exists in both pinned Mathlib epochs; it is not the historical
arithmetic upper. No new asymptotic prime-counting theorem is assumed. -/

noncomputable section
open Filter Real Set
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Weighted.S1
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

/-- Exact subtype-to-natural-number transport of nonsummable AP mass. -/
theorem m26_allowed_massInf : MassInf {d | AllowedPrime d} := by
  classical
  intro h
  have ha : IsUnit (9239:ZMod 18480) := by
    apply (ZMod.isUnit_iff_coprime 9239 18480).2
    decide
  let f : ℕ → ℝ := fun n => if (n:ZMod 18480)=9239 then log (n:ℝ)/n else 0
  have hs : Summable (f ∘ (Subtype.val : Nat.Primes → ℕ)) := by
    refine h.congr ?_
    intro d
    change MassWeight {p | AllowedPrime p} d = f d.1
    simp only [MassWeight, Set.mem_setOf_eq, AllowedPrime, f]
  have hi : Summable ({n : ℕ | n.Prime}.indicator f) :=
    (summable_subtype_iff_indicator (s:={n : ℕ | n.Prime}) (f:=f)).mp hs
  apply ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div ha
  refine hi.congr fun n=>?_
  by_cases hp : n.Prime
  · by_cases hm : (n:ZMod 18480)=9239
    · simp [Set.indicator, f, hp, hm, ArithmeticFunction.vonMangoldt.residueClass,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [Set.indicator, f, hp, hm, ArithmeticFunction.vonMangoldt.residueClass]
  · simp [Set.indicator, hp]

theorem m26_allowed_countRich : CountRich {d | AllowedPrime d} :=
  massInf_implies_countRich _ m26_allowed_massInf

/-- Cofinal power-count richness is monotone under set inclusion. -/
theorem m26_countRich_mono {A B : Set Nat.Primes} (h : A⊆B) (hA : CountRich A) :
    CountRich B := by
  intro ε hε hε1 X₀
  obtain ⟨X,hX,hcount⟩ := hA ε hε hε1 X₀
  exact ⟨X,hX,hcount.trans (by exact_mod_cast primeCountBelow_mono h X)⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
