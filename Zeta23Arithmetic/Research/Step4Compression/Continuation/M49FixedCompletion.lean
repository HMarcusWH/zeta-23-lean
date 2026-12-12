import Zeta23Arithmetic.Research.Step4Compression.Continuation.M22DefectCompletionCandidate
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletionData

/-!
M49 fixed-prefix completion candidate. Uncompiled. The period-generator
span is an explicit input. The source basis extension and integral local
block construction adapt M22/M25/M17 and Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
No claim of independent proof of retained period or height arithmetic.
-/

noncomputable section
open Real Matrix Finset Module LinearMap Submodule Parameters Data Space LevelPlaces.LevelForm
open scoped Matrix ComplexOrder BigOperators InnerProductSpace
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {P : Parameters} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {V δ : ℝ}

/-- Actual source generator extension on a fixed prefix, not another
selection of short rows. Adapted from the cited M25 construction. -/
theorem m49_fixed_completion_exists (D : Data P) (n : ℕ) (y : Fin n → D.rows) (V δ : ℝ)
    (hgen : PeriodGeneratorSpan D) (hi : LinearIndependent ℂ y)
    (hI : D.IndexLe y δ) (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) :
    Nonempty (M49FixedCompletion D n y V δ) := by
  classical
  obtain ⟨c,hc,s⟩ := hgen
  obtain ⟨e,he,hindex⟩ := hI
  choose k z hz hiz hdim using exists_extend_basis_of_span_eq_top hi
    ((s ▸ span_image (D.goodProjTranslate 1)).trans
      (by simp [range_smul,NeZero.ne,Module.End.one_eq_id]; rfl))
  choose ψ hψ ez using hz
  obtain ⟨θ,hfit⟩ := exists_isFitFamily D
  exact ⟨{
    k := k
    z := z
    period := c
    period_cost := hc
    generator := ψ
    generator_eq := ez
    generator_integral := fun a => (hψ a).1
    generator_norm := fun a => (hψ a).2
    θ := θ
    fit := hfit
    e := e
    sum_e := he
    prefix_index := hindex
    independent := hiz
    dim_eq := hdim
    prefix_cov := hy }⟩

/-- The good projection surcharge is paid on each of the same appended
rows, uniformly at all actual conjugate embeddings. -/
theorem m49_complement_norm (w : M49FixedCompletion D n y V δ) :
    ∀ σ a, (D.Θ 1 (w.z a)).normSqAt σ ≤ exp (m49Beta D) := by
  intro σ a
  exact w.generator_eq a ▸ normSqAt_goodProjTranslate_le (w.generator_norm a σ)

theorem m49_gamma_nonzero (w : M49FixedCompletion D n y V δ) :
    ∀ ι, m49Gamma D w.period w.θ ι ≠ 0 := by
  intro ι
  simp [m49Gamma]

/-- Retain the donor's explicit complex inverse for the determinant interfaces. -/
theorem m49_gamma_height_donor (w : M49FixedCompletion D n y V δ) :
    HeightLe (m49G D) (fun ι => (‖m49Gamma D w.period w.θ ι‖^2:)⁻¹) := by
  simpa [m49Gamma,m49G] using w.period_cost w.θ w.fit

/-- Literal frozen GammaHeight interface. The cast/inverse conversion is
proved, not accepted by relaxing the exact-type challenge. -/
theorem m49_gamma_height (w : M49FixedCompletion D n y V δ) :
    HeightLe (m49G D) (fun ι => (‖m49Gamma D w.period w.θ ι‖ ^ 2)⁻¹) := by
  simpa only [Complex.ofReal_inv, Complex.ofReal_pow] using m49_gamma_height_donor w

theorem m49_complement_integral (w : M49FixedCompletion D n y V δ) :
    ∀ (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]) (a : Fin w.k),
      m49Gamma D w.period w.θ ι • D.Θ (w.θ ι) (w.z a) ∈
        integralForms ⟨j⟩ := by
  intro ι j a
  exact w.generator_eq a ▸ goodProjTranslate_mem_integralForms ⟨j⟩
    (w.generator_integral a _ _ ⟨j⟩ (w.fit.1 ι)) 1

/-- The source's two-embedding integral-pairing predicate. It is not a
claim that j commutes with complex conjugation. -/
theorem m49_pairing_integral (w : M49FixedCompletion D n y V δ) :
    ∀ ι j, ∀ x ∈ m49Lattice D w.θ ι (j.comp (starRingEnd ℂ)),
      ∀ v ∈ m49Lattice D w.θ ι j, ‖j ⟪x,v⟫_ℂ‖ ≤ 1 := by
  intro ι j x hx v hv
  simpa using (norm_inner_le_one _ _ ⟨j⟩
    (fun g ↦ by erw [D.classAut_eq_bot_of_le_chosenLevel (Subgroup.map_mono fun _ h ↦
      funext fun _ ↦ (h (.inl _) ⟨⟩).2) (by bound [D.card_Y_le .refl])]) hx hv :)

/-- Literal block recombination diag(U_j, gamma I_k), derived using the
same e and the exact fixed prefix. Copied mechanism from M17, not new
integral arithmetic. -/
theorem m49_recombine (w : M49FixedCompletion D n y V δ) :
    ∀ ι j, ∃ M : Matrix (Fin n⊕Fin w.k) (Fin n⊕Fin w.k) ℂ,
      exp (-w.e ι.1)*‖j (m49Gamma D w.period w.θ ι)‖^w.k ≤ ‖j M.det‖ ∧
      ∀ i, ∑ l,M i l • D.Θ (w.θ ι) ((y ⊕ᵥ w.z) l) ∈ m49Lattice D w.θ ι j := by
  intro ι j
  exact (w.prefix_index _ ⟨j⟩ _ (w.fit.1 ι)).imp'
    ((algebraMap ..).mapMatrix · |>.fromBlocks 0 0 ((m49Gamma D w.period w.θ ι) • 1))
    (fun _ ↦ .imp (by grw [·]; simp [← RingHom.map_det, -RingHom.mapMatrix_apply])
      (by simpa [Matrix.one_apply] using! And.intro · (m49_complement_integral w ι j)))

/-- Both recombinations are exhibited simultaneously. Their determinant
product pays 2e_l, and retains the two possibly different gamma norms. -/
theorem m49_recombine_pair (w : M49FixedCompletion D n y V δ)
    (ι : PrimePadicIso) (j : ℂ →+* ℂ_[ι.1]) :
    let j' := j.comp (starRingEnd ℂ)
    ∃ M' M : Matrix (Fin n⊕Fin w.k) (Fin n⊕Fin w.k) ℂ,
      (∀ i, ∑ l,M' i l • D.Θ (w.θ ι) ((y ⊕ᵥ w.z) l) ∈ m49Lattice D w.θ ι j') ∧
      (∀ i, ∑ l,M i l • D.Θ (w.θ ι) ((y ⊕ᵥ w.z) l) ∈ m49Lattice D w.θ ι j) ∧
      exp (-2*w.e ι.1) * ‖j' (m49Gamma D w.period w.θ ι)‖^w.k *
        ‖j (m49Gamma D w.period w.θ ι)‖^w.k ≤ ‖j' M'.det‖ * ‖j M.det‖ := by
  dsimp only
  let j' := j.comp (starRingEnd ℂ)
  obtain ⟨M',ha',hi'⟩ := m49_recombine w ι j'
  obtain ⟨M,ha,hi⟩ := m49_recombine w ι j
  refine ⟨M',M,hi',hi,?_⟩
  have hp := mul_le_mul ha' ha (by positivity) (norm_nonneg _)
  have he : exp (-2*w.e ι.1) = exp (-w.e ι.1)*exp (-w.e ι.1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  convert hp using 1 <;> ring

end Zeta23Arithmetic.Research.Step4Compression.Continuation
