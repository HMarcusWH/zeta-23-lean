import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34GlobalWordDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33VacuumSourceDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33ActualArrowDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33TriangleOrderedDefs

/-! Independently stated M34 obligations for the source local saturation,
adelic word, literal vacuum series and ordered triangle factors. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open ComplexInnerProductSpace Fintype Gf Matrix.GeneralLinearGroup Matrix Module NumberField
  Parameters Space Valued WeilData WithZero
open Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped BigOperators InnerProductSpace
attribute [local instance] m34ResidueFintype

namespace Step4PR333Expected.M34ActualArchive

def LocalSaturation : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (b : GL n (𝔸f E)) (w : FinPlace E)
    (k l : GL n (LocField w)) (a : n → ℤ)
    (hk : k ∈ Kw n w) (hl : l ∈ Kw n w)
    (hb : b.map (evalAt w) = k*diagGL (fun i => (uniformizer w)^(a i))*l),
    v (((saturatingElem b).1.1.det) w) =
      WithZero.exp (-((∑ i : n,(-a i).toNat):ℤ))

def CosetWord : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (r : ℕ) (b : AutChar E) (A : Set (FinPlace E))
    (γ : Gf E n ⧸ localLevel n A),
    ∃ word : List (M34GlobalLetter (E:=E) (n:=n)),
      (∀ w,(m34EvalAt w word)⁻¹*(cosetRep γ).1.atPlace w ∈ Kw n w) ∧
      ‖vacuumCoeff (6*r) b (cosetRep γ).1‖ ≤ m34WordPrice (m34GlobalWeight r) word

def WordInjective : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (A : Set (FinPlace E))
    (code : (Gf E n ⧸ localLevel n A) → List (M34GlobalLetter (E:=E) (n:=n)))
    (hcode : ∀ γ w,(m34EvalAt w (code γ))⁻¹*(cosetRep γ).1.atPlace w ∈ Kw n w),
    Function.Injective code

def WordNonempty : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (A : Set (FinPlace E))
    (γ : Gf E n ⧸ localLevel n A) (hne : γ≠((1:Gf E n):Gf E n ⧸ localLevel n A))
    (word : List (M34GlobalLetter (E:=E) (n:=n)))
    (hword : ∀ w,(m34EvalAt w word)⁻¹*(cosetRep γ).1.atPlace w ∈ Kw n w),
    word≠[]

def HasSumOfBudget : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (r : ℕ) (b : AutChar E)
    (A : Set (FinPlace E)) (s : ℝ) (hs : 0 ≤ s) (hsmall : s<1)
    (hbudget : ∀ T : Finset (M34GlobalLetter (E:=E) (n:=n)),
      ∑ a ∈ T,m34GlobalWeight r a ≤ s),
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ s/(1-s) ∧ HasSum (fun γ : Gf E n ⧸ localLevel n A =>
      if γ=((1:Gf E n):Gf E n ⧸ localLevel n A) then 0 else ‖vacuumCoeff (6*r) b (cosetRep γ).1‖) δ

def LocalLetterPrice : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (w : FinPlace E) (r : ℕ) (hr : Fintype.card n=r) (hr6 : 6≤r),
    (∑ a : M34LocalLetter (n:=n) w,m34GlobalWeight r ⟨w,a⟩) ≤
      ((2:ℝ)^(r/2-3))⁻¹*((w.q.minFac:ℝ)^2)⁻¹

def LetterBudget : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (r : ℕ) (hr : Fintype.card n=r) (hr0 : 10000≤r)
    (hdeg : finrank ℚ E ≤ r^3) (S : Finset (M34GlobalLetter (E:=E) (n:=n))),
    (∑ a ∈ S,m34GlobalWeight r a) ≤ 1/(400*(r:ℝ))

def VacuumHasSum : Prop :=
  ∀ {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] (r m : ℕ) (hr : Fintype.card n=r) (hr0 : 10000≤r)
    (hm : 1 ≤ m) (hmr : m≤r) (hdeg : finrank ℚ E≤r^3)
    (b : AutChar E) (A : Set (FinPlace E)),
    ∃ δ : ℝ, 0≤δ ∧ δ≤1/(200*(m:ℝ)) ∧ HasSum (fun γ : Gf E n ⧸ localLevel n A =>
      if γ=((1:Gf E n):Gf E n ⧸ localLevel n A) then 0 else ‖vacuumCoeff (6*r) b (cosetRep γ).1‖) δ

def ArrowTail : Prop :=
  ∀ {P : Parameters} (D : Data P) (i : ℕ),
    ∃ δ : ℝ, 0≤δ ∧ δ≤1/(200*(D.m:ℝ)) ∧ HasSum (fun γ : D.m33ArrowCoset =>
      if γ=D.m33ArrowIdentity then 0 else ‖D.m33ArrowVacuum i γ‖) δ

def ChainFactors : Prop :=
  ∀ {P : Parameters} (D : Data P),
    ∃ (S : ℕ → End ℂ (D.triBase false)) (c : ℕ → ℂ) (K : ℂ),
      (∀ i < D.m, ∀ y : D.triBase false,
        ‖S i y-c i • y‖ ≤ ‖c i‖*(1/(200*(D.m:ℝ)))*‖y‖) ∧
      ∀ x y : D.triBase false,
        ⟪weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m x.1,
          weightedChain (D.triangleOrder false) (D.triLift false) 1 0 D.m y.1⟫_ℂ =
          K * ⟪x,m33OrderedGram S D.m 0 y⟫_ℂ

end Step4PR333Expected.M34ActualArchive
