import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33WalkMajorant
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Finset.Dedup

/-! M34: finite nonempty word counting, with an infinite alphabet allowed.
No global lattice graph, finite type of all vertices, or Euler product is needed.
Uncompiled candidate, not an admitted supplier. -/
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
open scoped BigOperators

variable {A J : Type*}

lemma m34_mem_words (letters : Finset A) (n : ℕ) (l : List A) :
    l ∈ m34Words letters n ↔ l.length = n ∧ ∀ a ∈ l, a ∈ letters := by
  classical
  induction n generalizing l with
  | zero => cases l <;> simp [m34Words]
  | succ n ih =>
    cases l with
    | nil => simp [m34Words]
    | cons a l => simp [m34Words,ih,Finset.mem_product, and_assoc, and_left_comm, and_comm]

lemma m34_word_price_nonneg (weight : A → ℝ) (h : ∀ a, 0 ≤ weight a) (l : List A) :
    0 ≤ m34WordPrice weight l := by
  induction l with
  | nil => simp [m34WordPrice]
  | cons a l ih => exact mul_nonneg (h a) ih

/-- Exact mass of all words of a fixed length, not an upper bound depending
on choices of lattice paths. Repeated letters and the empty word are allowed. -/
theorem m34_word_mass (letters : Finset A) (weight : A → ℝ) (n : ℕ) :
    (∑ l ∈ m34Words letters n, m34WordPrice weight l) = (∑ a ∈ letters,weight a)^n := by
  classical
  induction n with
  | zero => simp [m34Words,m34WordPrice]
  | succ n ih =>
    rw [m34Words, Finset.sum_image (show Set.InjOn (fun p : A × List A => p.1 :: p.2)
      (↑(letters ×ˢ m34Words letters n) : Set (A × List A)) by
        intro p hp q hq h
        exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)]
    rw [Finset.sum_product]
    change (∑ a ∈ letters, ∑ l ∈ m34Words letters n, weight a * m34WordPrice weight l) = _
    simp_rw [← Finset.mul_sum, ih]
    rw [← Finset.sum_mul,pow_succ]
    exact mul_comm _ _

/-- All selected words use only finitely many letters. Distinct endpoint
codes are paid once; the alphabet itself need not be finite or countable. -/
theorem m34_finite_word_bound (u : Finset J) (code : J → List A) (price : J → ℝ)
    (weight : A → ℝ) (s : ℝ) (hs : 0 ≤ s) (hsmall : s < 1)
    (hw : ∀ a, 0 ≤ weight a) (hbudget : ∀ T : Finset A, ∑ a ∈ T,weight a ≤ s)
    (hinj : Set.InjOn code (↑u : Set J)) (hne : ∀ j ∈ u, code j ≠ [])
    (hprice : ∀ j ∈ u, price j ≤ m34WordPrice weight (code j)) :
    (∑ j ∈ u,price j) ≤ s/(1-s) := by
  classical
  let T : Finset A := u.biUnion (fun j => (code j).toFinset)
  let N := ∑ j ∈ u,(code j).length
  let B := (Finset.range N).biUnion (fun n => m34Words T (n+1))
  have hsub : u.image code ⊆ B := by
    intro l hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    have hp : 0 < (code j).length := List.length_pos_iff_ne_nil.mpr (hne j hj)
    have hle : (code j).length ≤ N := Finset.single_le_sum (f:=fun i => (code i).length)
      (fun _ _ => Nat.zero_le _) hj
    apply Finset.mem_biUnion.mpr
    refine ⟨(code j).length-1,Finset.mem_range.mpr (by omega),?_⟩
    apply (m34_mem_words _ _ _).mpr
    exact ⟨by omega,fun a ha => Finset.mem_biUnion.mpr ⟨j,hj,List.mem_toFinset.mpr ha⟩⟩
  have hdis : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      (fun n => m34Words T (n+1)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro l hli hlj
    have h1 := (m34_mem_words T _ l).mp hli
    have h2 := (m34_mem_words T _ l).mp hlj
    exact hij (by omega)
  have hS : 0 ≤ ∑ a ∈ T, weight a := Finset.sum_nonneg (fun a _ => hw a)
  calc
    _ ≤ ∑ j ∈ u,m34WordPrice weight (code j) := Finset.sum_le_sum hprice
    _ = ∑ l ∈ u.image code,m34WordPrice weight l := (Finset.sum_image hinj).symm
    _ ≤ ∑ l ∈ B,m34WordPrice weight l := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun l _ _ => m34_word_price_nonneg weight hw l)
    _ = ∑ n ∈ Finset.range N,(∑ a ∈ T,weight a)^(n+1) := by
      dsimp [B]
      rw [Finset.sum_biUnion hdis]
      simp_rw [m34_word_mass]
    _ ≤ ∑ n ∈ Finset.range N,s^(n+1) := Finset.sum_le_sum (fun n _ =>
      pow_le_pow_left₀ hS (hbudget T) _)
    _ ≤ _ := m33_geometric_partial s hs hsmall N

/-- Right-coset orientation at every factor. Compact prefixes can be
absorbed into the next step, rather than counted as independent letters. -/
theorem m34_normalize_word {G L I : Type*} [Group G] (K : Subgroup G)
    (kind : L → I) (step : L → G) (D : I → G → Prop)
    (hrep : ∀ i g, D i g → ∃ a : L, kind a = i ∧ (step a)⁻¹*g ∈ K)
    (hleft : ∀ i k g, k ∈ K → D i g → D i (k*g)) :
    ∀ (l : List (I × G)), (∀ p ∈ l,D p.1 p.2) → ∀ k ∈ K,
      ∃ word : List L, word.map kind = l.map Prod.fst ∧
        ((word.map step).prod)⁻¹ * (k*(l.map Prod.snd).prod) ∈ K := by
  intro l
  induction l with
  | nil =>
    intro hl k hk
    exact ⟨[],rfl,by simpa using hk⟩
  | cons p l ih =>
    intro hl k hk
    obtain ⟨a,ha,haK⟩ := hrep p.1 (k*p.2) (hleft _ _ _ hk (hl p (by simp)))
    let k' := (step a)⁻¹*(k*p.2)
    obtain ⟨rest,hrest,hK⟩ := ih (fun q hq => hl q (by simp [hq])) k' haK
    refine ⟨a::rest,by simp [ha,hrest],?_⟩
    simpa [k',mul_assoc] using hK

end Zeta23Arithmetic.Research.Step4Compression.Continuation
