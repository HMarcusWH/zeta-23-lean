import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34LocalLettersDefs
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34WordCode

/-! M34 local alphabet on the actual local GL quotient. Uses the retained
HeckeGL minuscule classification (Levent Alpöge / Claude / Anthropic,
Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207).
No general DVR neighbor-classification theorem is assumed. Uncompiled. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
attribute [local instance] m34ResidueFintype
variable {E n : Type} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)

lemma m34_local_letter_card : Fintype.card (M34LocalLetter (n:=n) w) =
    2 * (Fintype.card (ResField w))^(Fintype.card n) := by
  simp only [M34LocalLetter, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun]

lemma m34_transpose_mem_Kw (g : GL n (LocField w)) :
    transposeGL g ∈ Kw n w ↔ g ∈ Kw n w := by
  have h := invTransposeGL_mem_intGL (O := (LocInt w).1) (g⁻¹)
  change transposeGL ((g⁻¹)⁻¹) ∈ Kw n w ↔ g⁻¹ ∈ Kw n w at h
  simpa only [inv_inv, inv_mem_iff] using h

lemma m34_transpose_mul_inv (g h : GL n (LocField w)) :
    transposeGL (g*h⁻¹) = (transposeGL h)⁻¹*transposeGL g := by
  apply Units.ext
  simp [transposeGL,Matrix.transpose_mul]

/-- A one-dimensional residue kernel has a generator. It is not necessary
to quotient the alphabet by scalar multiples. -/
lemma m34_line_generator (U : Submodule (ResField w) (n → ResField w))
    (hU : finrank (ResField w) U = 1) :
    ∃ v : n → ResField w, v ≠ 0 ∧ Submodule.span (ResField w) {v} = U := by
  haveI : Nontrivial U := (Module.finrank_pos_iff).mp (by rw [hU]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0:U)
  have ht := (finrank_eq_one_iff_of_nonzero v hv).mp hU
  refine ⟨v.1,fun h => hv (Subtype.ext h),?_⟩
  have hh := congrArg (Submodule.map U.subtype) ht
  simpa [Submodule.map_span] using hh

/-- One step is represented by one letter, modulo a RIGHT integral factor.
The retained kernel classification is for g*h^-1; transpose reverses it
for positive steps, while inversion does so for negative steps. -/
theorem m34_signed_step_rep (b : Bool) (g : GL n (LocField w))
    (hg : m34SignedStep w b g) : ∃ a : M34LocalLetter (n:=n) w,
      a.1 = b ∧ (m34LocalStep w a)⁻¹*g ∈ Kw n w := by
  classical
  cases b with
  | false =>
    have hd : g⁻¹ ∈ basicDoubleCoset n w 1 := by simpa [m34SignedStep] using hg
    let U := residueKer g⁻¹.1
    have hu : finrank (ResField w) U = 1 := finrank_residueKer hd
    obtain ⟨v,hv,hvU⟩ := m34_line_generator w U hu
    let a := basicCosetRep U
    have ha : a ∈ basicDoubleCoset n w 1 := by simpa [a,hu] using (basicCosetRep_spec U).1
    have he : residueKer (g⁻¹.1) = residueKer a.1 := (basicCosetRep_spec U).2.symm
    have hk := (mul_inv_mem_Kw_iff hd ha).mpr he
    refine ⟨(false,v),rfl,?_⟩
    simpa [m34LocalStep,hv,hvU,a,_root_.mul_inv_rev] using (inv_mem hk)
  | true =>
    have hd : g ∈ basicDoubleCoset n w 1 := by simpa [m34SignedStep] using hg
    have ht := transposeGL_mem_basicDoubleCoset.mpr hd
    let U := residueKer (transposeGL g).1
    have hu : finrank (ResField w) U = 1 := finrank_residueKer ht
    obtain ⟨v,hv,hvU⟩ := m34_line_generator w U hu
    let a := basicCosetRep U
    have ha : a ∈ basicDoubleCoset n w 1 := by simpa [a,hu] using (basicCosetRep_spec U).1
    have he : residueKer (transposeGL g).1 = residueKer a.1 := (basicCosetRep_spec U).2.symm
    have hk := (mul_inv_mem_Kw_iff ht ha).mpr he
    have hh := (m34_transpose_mem_Kw w _).mpr hk
    rw [m34_transpose_mul_inv] at hh
    have htg : transposeGL (transposeGL g) = g := by apply Units.ext; simp [transposeGL]
    rw [htg] at hh
    refine ⟨(true,v),rfl,?_⟩
    simpa [m34LocalStep,hv,hvU,a] using hh

/-- Compact prefixes preserve both signed step classes. -/
lemma m34_signed_step_left (b : Bool) (k g : GL n (LocField w))
    (hk : k ∈ Kw n w) (hg : m34SignedStep w b g) : m34SignedStep w b (k*g) := by
  cases b with
  | true =>
    have hd : g ∈ basicDoubleCoset n w 1 := by simpa [m34SignedStep] using hg
    simpa [m34SignedStep] using mul_mul_mem_basicDoubleCoset hd hk (one_mem (Kw n w))
  | false =>
    have hd : g⁻¹ ∈ basicDoubleCoset n w 1 := by simpa [m34SignedStep] using hg
    simpa [m34SignedStep,_root_.mul_inv_rev] using
      mul_mul_mem_basicDoubleCoset hd (one_mem (Kw n w)) (inv_mem hk)

/-- Local elementary steps normalized into the fixed finite alphabet,
retaining their signs and the exact local right coset. -/
theorem m34_local_normalize (l : List (Bool × GL n (LocField w)))
    (hl : ∀ p ∈ l,m34SignedStep w p.1 p.2) (k : GL n (LocField w)) (hk : k ∈ Kw n w) :
    ∃ word : List (M34LocalLetter (n:=n) w), word.map Prod.fst = l.map Prod.fst ∧
      ((word.map (m34LocalStep w)).prod)⁻¹*(k*(l.map Prod.snd).prod) ∈ Kw n w :=
  m34_normalize_word (Kw n w) Prod.fst (m34LocalStep w) (m34SignedStep w)
    (m34_signed_step_rep w) (m34_signed_step_left w) l hl k hk

end Zeta23Arithmetic.Research.Step4Compression.Continuation
