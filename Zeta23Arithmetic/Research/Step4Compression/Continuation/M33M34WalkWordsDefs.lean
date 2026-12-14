import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic

/-! Definitions for finite weighted walks and words. This module contains
only the finite constructions shared by the statement and proof scopes. -/

open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

noncomputable def m33WalkMass {X : Type*} (vertices : Finset X)
    (edge : X → X → ℝ) : ℕ → X → ℝ
  | 0, _ => 1
  | n+1, x => ∑ y ∈ vertices, edge x y * m33WalkMass vertices edge n y

/-- The weight of a literal path, with the initial vertex kept separately. -/
def m33PathWeight {X : Type*} (edge : X → X → ℝ) :
    ∀ n : ℕ, X → (Fin n → X) → ℝ
  | 0, _, _ => 1
  | n+1, x, f => edge x (f 0) * m33PathWeight edge n (f 0) (fun i => f i.succ)

noncomputable def m34Words {A : Type*} (letters : Finset A) : ℕ → Finset (List A)
  | 0 => {[]}
  | n+1 => by
    classical
    exact (letters ×ˢ m34Words letters n).image (fun p => p.1 :: p.2)

def m34WordPrice {A : Type*} (weight : A → ℝ) (l : List A) : ℝ := (l.map weight).prod

end Zeta23Arithmetic.Research.Step4Compression.Continuation
