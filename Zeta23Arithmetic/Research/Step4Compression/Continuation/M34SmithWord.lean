import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34LocalLetters
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34SmithWordDefs

/-! M34 local Smith-to-word bridge, using the retained Smith normal form
and diagonal minuscule lemma (Alpöge / Claude / Anthropic, Apache-2.0,
upstream lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207).
All bodies require elaboration at the pinned toolchain. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued WithZero
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)

/-- The nonzero entries of a Smith diagonal are promoted to units, not
assumed to be integral. -/
lemma m34_local_smith_units (g : GL n (LocField w)) :
    ∃ k ∈ Kw n w, ∃ l ∈ Kw n w, ∃ d : n → (LocField w)ˣ,
      g = k*diagGL d*l := by
  obtain ⟨k,hk,l,hl,d,hd⟩ :=
    (isValuationPair_valuationSubring (LocInt w)).smith_normal_form g.1
  have hdet : (∏ i,d i) ≠ 0 := by
    intro hz
    have H := congrArg Matrix.det hd
    simp only [Matrix.det_mul,Matrix.det_diagonal,hz,mul_zero,zero_mul] at H
    exact g.det.ne_zero H
  have hne (i : n) : d i ≠ 0 := fun h => hdet (Finset.prod_eq_zero (Finset.mem_univ i) h)
  let u (i : n) := Units.mk0 (d i) (hne i)
  refine ⟨k,hk,l,hl,u,?_⟩
  apply Units.ext
  simpa [u] using hd

/-- Integer exponents, including negative exponents; no real-rpow in the
local word construction. -/
lemma m34_uniformizer_valuation (a : ℤ) :
    v (((uniformizer w)^a : (LocField w)ˣ).1) = WithZero.exp (-a) := by
  have hne : v (((uniformizer w)^a : (LocField w)ˣ).1) ≠ 0 := by simp
  have hlog : (v (((uniformizer w)^a : (LocField w)ˣ).1)).log = -a := by
    simp [map_zpow₀, v_uniformizer]
  rw [← hlog,WithZero.exp_log hne]

private lemma m34_normalized_unit_valuation (d : (LocField w)ˣ) :
    v (((uniformizer w) ^ (v d.1).log * d : (LocField w)ˣ).1) = 1 := by
  change v ((((uniformizer w) ^ (v d.1).log : (LocField w)ˣ).1) * d.1) = 1
  rw [map_mul, m34_uniformizer_valuation]
  have hv : v d.1 ≠ 0 := by simp
  rw [WithZero.exp_neg, WithZero.exp_log hv, inv_mul_cancel₀ hv]

private lemma m34_diagGL_mem_intGL {K : Type} [Field K] (O : Subring K)
    (e : n → Kˣ) (he : ∀ i, (e i).1 ∈ O ∧ ((e i)⁻¹).1 ∈ O) :
    diagGL e ∈ intGL n O := by
  classical
  have entries (d : n → Kˣ) (hd : ∀ i, (d i).1 ∈ O) (i j : n) :
      diagGL d i j ∈ O := by
    change Matrix.diagonal (fun k => (d k).1) i j ∈ O
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using hd i
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact O.zero_mem
  refine mem_intGL.2 ⟨entries e (fun i => (he i).1), ?_⟩
  rw [← (diagGL : (n → Kˣ) →* GL n K).map_inv e]
  exact entries e⁻¹ (fun i => (he i).2)

private lemma m34_diagGL_separate_powers {K : Type} [Field K] (u : Kˣ)
    (d : n → Kˣ) (a : n → ℤ) :
    diagGL d = diagGL (fun i => u ^ (a i)) * diagGL (fun i => u ^ (-a i) * d i) := by
  rw [← map_mul]
  congr 1
  funext i
  change d i = u ^ (a i) * (u ^ (-a i) * d i)
  rw [← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]

private lemma m34_smith_powers_of_integral_units {K : Type} [Field K] (O : Subring K)
    (u : Kˣ) (exponent : Kˣ → ℤ)
    (hIntegral : ∀ d : Kˣ,
      (u ^ (-exponent d) * d).1 ∈ O ∧ ((u ^ (-exponent d) * d)⁻¹).1 ∈ O)
    (g : GL n K) (smith : ∃ k ∈ intGL n O, ∃ l ∈ intGL n O,
      ∃ d : n → Kˣ, g = k * diagGL d * l) :
    ∃ k ∈ intGL n O, ∃ l ∈ intGL n O, ∃ a : n → ℤ,
      g = k * diagGL (fun i => u ^ (a i)) * l := by
  obtain ⟨k, hk, l, hl, d, hd⟩ := smith
  let a (i : n) : ℤ := exponent (d i)
  let e (i : n) : Kˣ := u ^ (-a i) * d i
  have he (i : n) : (e i).1 ∈ O ∧ ((e i)⁻¹).1 ∈ O := hIntegral (d i)
  have heK : diagGL e ∈ intGL n O := m34_diagGL_mem_intGL O e he
  have hdiag : diagGL d = diagGL (fun i => u ^ (a i)) * diagGL e :=
    m34_diagGL_separate_powers u d a
  refine ⟨k, hk, diagGL e * l, mul_mem heK hl, a, ?_⟩
  calc
    g = k * diagGL d * l := hd
    _ = k * (diagGL (fun i => u ^ (a i)) * diagGL e) * l :=
      congrArg (fun x : GL n K => k * x * l) hdiag
    _ = k * diagGL (fun i => u ^ (a i)) * (diagGL e * l) := by simp only [mul_assoc]

private lemma m34_normalized_unit_integral (d : (LocField w)ˣ) :
    let e : (LocField w)ˣ := (uniformizer w) ^ (-(-(v d.1).log)) * d
    e.1 ∈ (LocInt w).1 ∧ (e⁻¹).1 ∈ (LocInt w).1 := by
  let e : (LocField w)ˣ := (uniformizer w) ^ (-(-(v d.1).log)) * d
  have he : v e.1 = 1 := by
    simpa only [e, neg_neg] using m34_normalized_unit_valuation w d
  have heInv : v (e⁻¹).1 = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, he, inv_one]
  refine ⟨(ValuationSubring.mem_toSubring (LocInt w) e.1).2 ?_,
    (ValuationSubring.mem_toSubring (LocInt w) (e⁻¹).1).2 ?_⟩
  · exact (mem_LocInt (w' := w)).2 he.le
  · exact (mem_LocInt (w' := w)).2 heInv.le

/-- Absorb the valuation-zero unit of each diagonal entry into the right
integral matrix, leaving literal uniformizer powers. -/
theorem m34_local_smith_powers (g : GL n (LocField w)) :
    ∃ k ∈ Kw n w, ∃ l ∈ Kw n w, ∃ a : n → ℤ,
      g = k*diagGL (fun i => (uniformizer w)^(a i))*l := by
  exact m34_smith_powers_of_integral_units (n := n) (K := LocField w)
    (LocInt w).1 (uniformizer w) (fun d : (LocField w)ˣ => -(v d.1).log)
    (m34_normalized_unit_integral w) g (m34_local_smith_units w g)

lemma m34_diag_atom_mem (j : n) : m34DiagAtom w j ∈ basicDoubleCoset n w 1 := by
  classical
  simpa [m34DiagAtom] using (diagGL_mem_basicDoubleCoset (v_uniformizer w) ({j}:Finset n)).1

lemma m34_atom_word_spec (j : n) (a : ℤ) :
    (m34AtomWord w j a).length = a.natAbs ∧
    (∀ p ∈ m34AtomWord w j a,m34SignedStep w p.1 p.2) ∧
    ((m34AtomWord w j a).map Prod.snd).prod = (m34DiagAtom w j)^a := by
  cases a <;> simp [m34AtomWord,m34SignedStep,m34_diag_atom_mem,zpow_negSucc]

/-- The actual diagonal matrix has an elementary word with its precise
Smith length; no overshoot or cancellation of the requested length. -/
theorem m34_diagonal_steps (a : n → ℤ) (U : Finset n) :
    ∃ word : List (Bool × GL n (LocField w)),
      word.length = ∑ i ∈ U,(a i).natAbs ∧
      (∀ p ∈ word,m34SignedStep w p.1 p.2) ∧
      (word.map Prod.snd).prod = diagGL (fun i => if i ∈ U then
        (uniformizer w)^(a i) else 1) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, by simp, ?_⟩
    simp only [List.map_nil, List.prod_nil, Finset.notMem_empty, ite_false]
    exact (map_one (diagGL : (n → (LocField w)ˣ) →* GL n (LocField w))).symm
  | @insert j U hj ih =>
    obtain ⟨l,hlen,hstep,hprod⟩ := ih
    obtain ⟨ha,hb,hc⟩ := m34_atom_word_spec w j (a j)
    refine ⟨m34AtomWord w j (a j) ++ l,?_,?_,?_⟩
    · simp [ha,hlen,hj]
    · intro p hp
      exact (List.mem_append.mp hp).elim (hb p) (hstep p)
    · rw [List.map_append,List.prod_append,hc,hprod,m34DiagAtom,← map_zpow,← map_mul]
      congr 1
      ext i
      by_cases hij : i=j
      · subst i; simp [hj]
      · simp [hij]

/-- The right compact factor is free. Normalize the signed word into the
fixed vector alphabet without changing its length. -/
theorem m34_smith_word (g k l : GL n (LocField w)) (a : n → ℤ)
    (hk : k ∈ Kw n w) (hl : l ∈ Kw n w)
    (hg : g=k*diagGL (fun i => (uniformizer w)^(a i))*l) :
    ∃ word : List (M34LocalLetter (n:=n) w),
      word.length = ∑ i : n,(a i).natAbs ∧
      ((word.map (m34LocalStep w)).prod)⁻¹*g ∈ Kw n w := by
  obtain ⟨steps,hs,hstep,hprod⟩ := m34_diagonal_steps w a Finset.univ
  obtain ⟨word,hw,hK⟩ := m34_local_normalize w steps hstep k hk
  refine ⟨word,?_,?_⟩
  · have hh := congrArg List.length hw
    simpa [hs] using hh
  · rw [hg]
    have hp : (steps.map Prod.snd).prod = diagGL (fun i => (uniformizer w)^(a i)) := by
      simpa using hprod
    rw [hp] at hK
    simpa [mul_assoc] using mul_mem hK hl

/-- Actual local coset representation by a word of Smith length. The
Smith diagonal is returned for the multiplier calculation of the same word. -/
theorem m34_local_word (g : GL n (LocField w)) :
    ∃ k ∈ Kw n w, ∃ l ∈ Kw n w, ∃ a : n → ℤ,
      g=k*diagGL (fun i => (uniformizer w)^(a i))*l ∧
      ∃ word : List (M34LocalLetter (n:=n) w),
        word.length = ∑ i : n,(a i).natAbs ∧
        ((word.map (m34LocalStep w)).prod)⁻¹*g ∈ Kw n w := by
  obtain ⟨k,hk,l,hl,a,hg⟩ := m34_local_smith_powers w g
  exact ⟨k,hk,l,hl,a,hg,m34_smith_word w g k l a hk hl hg⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
