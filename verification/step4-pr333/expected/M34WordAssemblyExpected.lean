import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34WordAssemblyDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Independent finite word and scalar price obligations from M34. -/
open scoped BigOperators
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Step4PR333Expected.M34WordAssembly

def AppendDecode.{u,v} : Prop := ∀ {P : Type u} {A : P → Type v} [DecidableEq P]
    (p : P) (s t : List (Sigma A)), m34Decode p (s ++ t) = m34Decode p s ++ m34Decode p t

def SameIndexDecode.{u,v} : Prop := ∀ {P : Type u} {A : P → Type v} [DecidableEq P]
    (p : P) (s : List (A p)), m34Decode p (List.map (Sigma.mk p) s) = s

def OtherIndexDecode.{u,v} : Prop := ∀ {P : Type u} {A : P → Type v} [DecidableEq P]
    (p q : P), q ≠ p → ∀ s : List (A q), m34Decode p (List.map (Sigma.mk q) s) = []

def Assemble.{u,v} : Prop := ∀ {P : Type u} {A : P → Type v} [DecidableEq P]
    (S : Finset P) (parts : ∀ p, List (A p)) (price : Sigma A → ℝ),
      ∃ w : List (Sigma A), (∀ p, m34Decode p w = if p ∈ S then parts p else []) ∧
        m34WordPrice price w = ∏ p ∈ S, m34WordPrice (price ∘ Sigma.mk p) (parts p)

def ConstantPrice.{u} : Prop := ∀ {L : Type u} (q : ℝ) (s : List L),
    m34WordPrice (fun _ : L => q) s = q ^ s.length

def IntegerVacuumPrice : Prop := ∀ (r : ℕ) (N Q : ℝ), 1 ≤ N → Q = N ^ 2 →
    (N ^ (3 * r))⁻¹ ≤ (Q ^ (r + r / 2))⁻¹

def ScalarLetterPrice : Prop := ∀ (q p : ℝ) (r : ℕ), 2 ≤ q → 0 < p → p ≤ q → 6 ≤ r →
    (2 * q ^ r) * (q ^ (r + r / 2))⁻¹ ≤ ((2 : ℝ) ^ (r / 2 - 3))⁻¹ * (p ^ 2)⁻¹

end Step4PR333Expected.M34WordAssembly
