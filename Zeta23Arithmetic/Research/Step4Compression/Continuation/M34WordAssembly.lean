import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34WordAssemblyDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M34 finite dependent word assembly and scalar prices. The archived word assembly is
attributed to Alpöge / Claude / Anthropic, Apache-2.0. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

section Assemble
variable {P : Type*} {A : P → Type*} [DecidableEq P]

lemma m34_decode_append (p : P) (l l' : List (Sigma A)) :
    m34Decode p (l++l') = m34Decode p l ++ m34Decode p l' := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a.1=p <;> simp [m34Decode,h,ih]

lemma m34_decode_same (p : P) (l : List (A p)) :
    m34Decode p (l.map (Sigma.mk p)) = l := by
  induction l <;> simp_all [m34Decode]

lemma m34_decode_other (p q : P) (h : q≠p) (l : List (A q)) :
    m34Decode p (l.map (Sigma.mk q)) = [] := by
  induction l <;> simp_all [m34Decode]

/-- Assemble the exact local words in a finite support, without choosing
an order on all finite places or comparing dependent local fields. -/
theorem m34_assemble_words (T : Finset P) (l : ∀ p,List (A p)) (weight : Sigma A → ℝ) :
    ∃ word : List (Sigma A),
      (∀ p,m34Decode p word = if p∈T then l p else []) ∧
      m34WordPrice weight word = ∏ p ∈ T,m34WordPrice (weight ∘ Sigma.mk p) (l p) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨[],by simp [m34Decode,m34WordPrice]⟩
  | @insert q T hq ih =>
    obtain ⟨rest,hrest,hprice⟩ := ih
    refine ⟨(l q).map (Sigma.mk q)++rest,?_,?_⟩
    · intro p
      rw [m34_decode_append,hrest]
      by_cases hp : p=q
      · subst p; simp [m34_decode_same,hq]
      · rw [m34_decode_other p q (fun hqp => hp hqp.symm)]
        simp [hp]
    · rw [m34WordPrice,List.map_append,List.prod_append,List.map_map]
      change m34WordPrice (weight ∘ Sigma.mk q) (l q)*m34WordPrice weight rest = _
      rw [hprice,Finset.prod_insert hq]

lemma m34_constant_word_price {L : Type*} (q : ℝ) (l : List L) :
    m34WordPrice (fun _ : L => q) l = q^l.length := by
  induction l with
  | nil => simp [m34WordPrice]
  | cons a l ih =>
    change q * m34WordPrice (fun _ : L => q) l = q ^ (l.length + 1)
    rw [ih, pow_succ, mul_comm]

end Assemble

/-- An elementary integer-exponent comparison. N is the exact positive
index, not a local determinant with a missing conjugate-place factor. -/
lemma m34_integer_vacuum_price (r : ℕ) (N Q : ℝ) (hN : 1 ≤ N) (hQ : Q=N^2) :
    (N^(3*r))⁻¹ ≤ (Q^(r+r/2))⁻¹ := by
  rw [hQ,← pow_mul]
  have he : 2*(r+r/2)≤3*r := by omega
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN he)

/-- Integer letter weight: r+floor(r/2) is at most the exact 3r/2.
The minFac square majorant is paid by a retained number-field lemma. -/
theorem m34_letter_scalar (q p : ℝ) (r : ℕ) (hq : 2≤q) (hp : 0<p) (hpq : p≤q)
    (hr : 6≤r) :
    (2*q^r)*(q^(r+r/2))⁻¹ ≤ ((2:ℝ)^(r/2-3))⁻¹*(p^2)⁻¹ := by
  have hq0 : 0<q := by linarith
  let k := r/2-1
  have hk : 2≤k := by dsimp [k]; omega
  have hkr : k+1=r/2 := by dsimp [k]; omega
  have hk2 : k-2=r/2-3 := by dsimp [k]; omega
  have hs : (2*q^r)*(q^(r+r/2))⁻¹ = 2*(q^(r/2))⁻¹ := by
    rw [pow_add]
    field_simp [hq0.ne'] <;> ring
  calc
    _ = 2*(q^(r/2))⁻¹ := hs
    _ = (2/q)*(q^k)⁻¹ := by
      rw [← hkr,pow_succ]
      field_simp [hq0.ne'] <;> ring
    _ ≤ (q^k)⁻¹ := by
      have htwo : (2 : ℝ) / q ≤ 1 := (div_le_iff₀ hq0).mpr (by simpa only [one_mul] using hq)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right htwo (show 0 ≤ (q^k)⁻¹ by positivity)
    _ ≤ ((2:ℝ)^(k-2)*p^2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      calc
        _ ≤ q^(k-2)*q^2 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hq _)
          (pow_le_pow_left₀ hp.le hpq 2) (by positivity) (by positivity)
        _ = q^k := by rw [← pow_add]; congr 1; omega
    _ = _ := by rw [mul_inv,hk2]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
