import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34GlobalWordDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34SaturationPrice
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34WordAssembly
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33VacuumSource
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33WalkMajorant
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34WordCode

/-! M34 assemble words from finitely many local components, on the actual
coset type. Word weights are integer powers (a safe one-sided majorant).
Retained source theorems attributed to Alpöge / Claude / Anthropic, Apache-2.0.
Uncompiled, with the finite-place budget still explicit in the last receiver. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued WithZero WeilData Gf
open scoped BigOperators

namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]

/-- Literal source word for each actual coset representative. A separate
normal form for the inverse uses the same exponents with opposite signs.
The endpoint is exactly the given tuple of right local cosets. -/
theorem m34_actual_coset_word (r : ℕ) (b : AutChar E) (A : Set (FinPlace E))
    (γ : Gf E n ⧸ localLevel n A) :
    ∃ word : List (M34GlobalLetter (E:=E) (n:=n)),
      (∀ w,(m34EvalAt w word)⁻¹*(cosetRep γ).1.atPlace w ∈ Kw n w) ∧
      ‖vacuumCoeff (6*r) b (cosetRep γ).1‖ ≤ m34WordPrice (m34GlobalWeight r) word := by
  classical
  let g := (cosetRep γ).1
  have hfinite : {w : FinPlace E | g.atPlace w ∉ Kw n w}.Finite := by
    simpa [Filter.eventually_cofinite] using g.eventually_atPlace_mem_Kw
  let T := hfinite.toFinset
  have hgood (w : FinPlace E) (hw : w∉T) : g.atPlace w ∈ Kw n w := by
    simpa [T] using hw
  have H (w : FinPlace E) : ∃ k ∈ Kw n w, ∃ l ∈ Kw n w, ∃ a : n→ℤ,
      g.atPlace w=k*diagGL (fun i => (uniformizer w)^(a i))*l ∧
      (w∉T → a=0) ∧ ∃ word : List (M34LocalLetter (n:=n) w),
        word.length=∑ i : n,(a i).natAbs ∧
        ((word.map (m34LocalStep w)).prod)⁻¹*g.atPlace w ∈ Kw n w := by
    by_cases hw : w∈T
    · obtain ⟨k,hk,l,hl,a,ha,word,hlen,hword⟩ := m34_local_word w (g.atPlace w)
      exact ⟨k,hk,l,hl,a,ha,fun h => False.elim (h hw),word,hlen,hword⟩
    · exact ⟨g.atPlace w,hgood w hw,1,one_mem _,0,by simp [← Pi.one_def],fun _ => rfl,[],by simp,by simpa using hgood w hw⟩
  choose k hk l hl a hsmith ha word hlen hword using H
  let neg (w : FinPlace E) := ∑ i : n,(-a w i).toNat
  let pos (w : FinPlace E) := ∑ i : n,(a w i).toNat
  have hnzero (w : FinPlace E) (hw : w∉T) : neg w=0 := by simp [neg,ha w hw]
  have hpzero (w : FinPlace E) (hw : w∉T) : pos w=0 := by simp [pos,ha w hw]
  have hn := m34_index_product_of_local_prices g T neg hnzero (fun w => by
    simpa [neg, Nat.cast_sum] using m34_local_sat_det g.1 w (k w) (l w) (a w) (hk w) (hl w) (hsmith w))
  have hInv (w : FinPlace E) : (g⁻¹).atPlace w=(l w)⁻¹*
      diagGL (fun i => (uniformizer w)^(-a w i))*(k w)⁻¹ := by
    have hdiag : (diagGL (fun i => (uniformizer w)^(a w i)))⁻¹ =
        diagGL (fun i => (uniformizer w)^(-a w i)) := by
      rw [← map_inv]
      exact congrArg diagGL (funext fun i => (_root_.zpow_neg _ _).symm)
    rw [map_inv,hsmith,_root_.mul_inv_rev,_root_.mul_inv_rev,hdiag,mul_assoc]
  have hp := m34_index_product_of_local_prices g⁻¹ T pos hpzero (fun w => by
    simpa [pos, Nat.cast_sum] using m34_local_sat_det (g⁻¹).1 w (l w)⁻¹ (k w)⁻¹ (fun i => -a w i)
      (inv_mem (hl w)) (inv_mem (hk w)) (hInv w))
  have hlen' (w : FinPlace E) : (word w).length=neg w+pos w := by
    rw [hlen]
    dsimp only [neg,pos]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    cases a w i <;> simp
  obtain ⟨all,hdecode,hallprice⟩ := m34_assemble_words T word (m34GlobalWeight r)
  refine ⟨all,?_,?_⟩
  · intro w
    rw [m34EvalAt,hdecode]
    by_cases hw : w∈T
    · simpa [hw] using hword w
    · simpa [hw] using hgood w hw
  · let N := ‖finMultiplier g‖ ^ 2
    let Q := ∏ w ∈ T,(w.q:ℝ)^(word w).length
    have hN : 1 ≤ N := by
      dsimp [N]
      rw [hn]
      exact Finset.one_le_prod₀ (fun w _ => one_le_pow₀ (by exact_mod_cast w.one_lt_q.le))
    have hp' : N=∏ w ∈ T,(w.q:ℝ)^pos w := by
      simpa [N,finMultiplier_inv] using hp
    have hQ : Q=N^2 := by
      dsimp [Q]
      simp_rw [hlen',pow_add,Finset.prod_mul_distrib]
      rw [← hn,← hp']
      exact (pow_two N).symm
    have hwprice : m34WordPrice (m34GlobalWeight r) all=(Q^(r+r/2))⁻¹ := by
      rw [hallprice]
      simp_rw [Function.comp_def,m34GlobalWeight,m34_constant_word_price,inv_pow,← pow_mul]
      dsimp [Q]
      rw [Finset.prod_inv_distrib,← Finset.prod_pow]
      apply congrArg Inv.inv
      apply Finset.prod_congr rfl
      intro w _
      rw [← pow_mul,Nat.mul_comm]
    have hvac : ‖vacuumCoeff (6*r) b g‖=(N^(3*r))⁻¹ := by
      simp only [vacuumCoeff,norm_inv,norm_mul,norm_pow,Circle.norm_coe,one_mul]
      dsimp [N]
      rw [← pow_mul,show 6*r=2*(3*r) by omega]
    rw [hwprice,hvac]
    exact m34_integer_vacuum_price r N Q hN hQ

/-- No double-coset counting: equality of full word codes forces equality
of the exact original right cosets by M33's local tuple injection. -/
lemma m34_actual_word_injective (A : Set (FinPlace E))
    (code : (Gf E n ⧸ localLevel n A) → List (M34GlobalLetter (E:=E) (n:=n)))
    (hcode : ∀ γ w,(m34EvalAt w (code γ))⁻¹*(cosetRep γ).1.atPlace w ∈ Kw n w) :
    Function.Injective code := by
  intro γ γ' h
  apply m33_local_coset_tuple_injective A
  funext w
  apply QuotientGroup.eq.mpr
  have h1 := hcode γ w
  have h2 := hcode γ' w
  rw [← h] at h2
  simpa [_root_.mul_inv_rev,mul_assoc] using mul_mem (inv_mem h1) h2

lemma m34_actual_word_nonempty (A : Set (FinPlace E))
    (γ : Gf E n ⧸ localLevel n A) (hne : γ≠((1:Gf E n):Gf E n ⧸ localLevel n A))
    (word : List (M34GlobalLetter (E:=E) (n:=n)))
    (hword : ∀ w,(m34EvalAt w word)⁻¹*(cosetRep γ).1.atPlace w ∈ Kw n w) : word≠[] := by
  intro hz
  have hK : (cosetRep γ).1 ∈ localLevel n A := by
    rw [mem_localLevel]
    intro w hw
    simpa [hz,m34EvalAt,m34Decode] using hword w
  apply hne
  exact (m33_cosetRep_mk A γ).symm.trans (QuotientGroup.eq.mpr (by simpa using inv_mem hK))

/-- Actual absolute vacuum series from an explicit global alphabet budget.
This now has no arbitrary local path or source Gram premise. -/
theorem m34_vacuum_hasSum_of_letter_budget (r : ℕ) (b : AutChar E)
    (A : Set (FinPlace E)) (s : ℝ) (hs : 0 ≤ s) (hsmall : s<1)
    (hbudget : ∀ T : Finset (M34GlobalLetter (E:=E) (n:=n)),
      ∑ a ∈ T,m34GlobalWeight r a ≤ s) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ s/(1-s) ∧ HasSum (fun γ : Gf E n ⧸ localLevel n A =>
      if γ=((1:Gf E n):Gf E n ⧸ localLevel n A) then 0 else ‖vacuumCoeff (6*r) b (cosetRep γ).1‖) δ := by
  classical
  let γ0 := ((1:Gf E n):Gf E n ⧸ localLevel n A)
  choose code hc hp using fun γ => m34_actual_coset_word (n:=n) r b A γ
  have hi := m34_actual_word_injective A code hc
  apply m33_hasSum_of_finite_bound
  · intro γ; split_ifs <;> positivity
  · intro u
    have hsum : (∑ γ ∈ u, if γ=γ0 then 0 else ‖vacuumCoeff (6*r) b (cosetRep γ).1‖) =
        ∑ γ ∈ u.filter (fun γ => γ≠γ0), ‖vacuumCoeff (6*r) b (cosetRep γ).1‖ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro γ hγ
      by_cases h : γ=γ0 <;> simp [h]
    change (∑ γ ∈ u, if γ=γ0 then 0 else ‖vacuumCoeff (6*r) b (cosetRep γ).1‖) ≤ _
    rw [hsum]
    exact m34_finite_word_bound (u.filter (fun γ => γ≠γ0)) code
      (fun γ => ‖vacuumCoeff (6*r) b (cosetRep γ).1‖) (m34GlobalWeight r) s hs hsmall
      (fun a => by unfold m34GlobalWeight; positivity) hbudget hi.injOn
      (fun γ hγ => m34_actual_word_nonempty A γ (Finset.mem_filter.mp hγ).2 _ (hc γ))
      (fun γ _ => hp γ)

end Zeta23Arithmetic.Research.Step4Compression.Continuation
