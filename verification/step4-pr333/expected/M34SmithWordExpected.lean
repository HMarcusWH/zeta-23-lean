import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34SmithWordDefs

/-! Independent exact statements of the archived M34 local Smith-to-word results. -/

noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued WithZero
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Step4PR333Expected.M34SmithWord

def SmithUnits : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) (g : GL n (LocField w)),
    ∃ k ∈ Kw n w, ∃ l ∈ Kw n w, ∃ d : n → (LocField w)ˣ, g = k * diagGL d * l

def UniformizerValuation : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] (w : FinPlace E) (a : ℤ),
    v (((uniformizer w)^a : (LocField w)ˣ).1) = WithZero.exp (-a)

def SmithPowers : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) (g : GL n (LocField w)),
    ∃ k ∈ Kw n w, ∃ l ∈ Kw n w, ∃ a : n → ℤ,
      g = k * diagGL (fun i => (uniformizer w)^(a i)) * l

def AtomMembership : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) (j : n),
    m34DiagAtom w j ∈ basicDoubleCoset n w 1

def AtomWordSpec : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) (j : n) (a : ℤ),
    (m34AtomWord w j a).length = a.natAbs ∧
    (∀ p ∈ m34AtomWord w j a, m34SignedStep w p.1 p.2) ∧
    ((m34AtomWord w j a).map Prod.snd).prod = (m34DiagAtom w j)^a

def DiagonalSteps : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) (a : n → ℤ) (U : Finset n),
    ∃ word : List (Bool × GL n (LocField w)),
      word.length = ∑ i ∈ U, (a i).natAbs ∧
      (∀ p ∈ word, m34SignedStep w p.1 p.2) ∧
      (word.map Prod.snd).prod = diagGL (fun i => if i ∈ U then (uniformizer w)^(a i) else 1)

def SmithWord : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)
    (g k l : GL n (LocField w)) (a : n → ℤ), k ∈ Kw n w → l ∈ Kw n w →
    g = k * diagGL (fun i => (uniformizer w)^(a i)) * l →
    ∃ word : List (M34LocalLetter (n:=n) w),
      word.length = ∑ i : n, (a i).natAbs ∧
      ((word.map (m34LocalStep w)).prod)⁻¹ * g ∈ Kw n w

def LocalWord : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) (g : GL n (LocField w)),
    ∃ k ∈ Kw n w, ∃ l ∈ Kw n w, ∃ a : n → ℤ,
      g = k * diagGL (fun i => (uniformizer w)^(a i)) * l ∧
      ∃ word : List (M34LocalLetter (n:=n) w),
        word.length = ∑ i : n, (a i).natAbs ∧
        ((word.map (m34LocalStep w)).prod)⁻¹ * g ∈ Kw n w

end Step4PR333Expected.M34SmithWord
