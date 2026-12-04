import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34LocalLettersDefs

/-! Independent exact statements of the archived M34 local alphabet results. -/

noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued WithZero
open Zeta23Arithmetic.Research.Step4Compression.Continuation

attribute [local instance] m34ResidueFintype

namespace Step4PR333Expected.M34LocalLetters

def LocalLetterCard : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E),
    Fintype.card (M34LocalLetter (n:=n) w) = 2 * (Fintype.card (ResField w)) ^ (Fintype.card n)

def TransposeIntegral : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) (g : GL n (LocField w)),
    transposeGL g ∈ Kw n w ↔ g ∈ Kw n w

def TransposeMulInv : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E) (g h : GL n (LocField w)),
    transposeGL (g * h⁻¹) = (transposeGL h)⁻¹ * transposeGL g

def LineGenerator : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)
    (U : Submodule (ResField w) (n → ResField w)), finrank (ResField w) U = 1 →
    ∃ v : n → ResField w, v ≠ 0 ∧ Submodule.span (ResField w) {v} = U

def SignedStepRep : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)
    (b : Bool) (g : GL n (LocField w)), m34SignedStep w b g →
    ∃ a : M34LocalLetter (n:=n) w, a.1 = b ∧ (m34LocalStep w a)⁻¹ * g ∈ Kw n w

def SignedStepLeft : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)
    (b : Bool) (k g : GL n (LocField w)), k ∈ Kw n w → m34SignedStep w b g →
    m34SignedStep w b (k * g)

def LocalNormalize : Prop :=
  ∀ {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)
    (l : List (Bool × GL n (LocField w))), (∀ p ∈ l, m34SignedStep w p.1 p.2) →
    ∀ (k : GL n (LocField w)), k ∈ Kw n w →
    ∃ word : List (M34LocalLetter (n:=n) w), word.map Prod.fst = l.map Prod.fst ∧
      ((word.map (m34LocalStep w)).prod)⁻¹ * (k * (l.map Prod.snd).prod) ∈ Kw n w

end Step4PR333Expected.M34LocalLetters
