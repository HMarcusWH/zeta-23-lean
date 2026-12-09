import Zeta23Arithmetic.Research.Step4Compression.Continuation.M48ServedClearance

/-!
R2-02: actual marked-column depth to physical projected-row clearing.
The marked gauges, seesaw, good projector and generic quotient pivots retain
Alpöge / Claude / Anthropic attribution, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.

The new bridge tests the literal ramified preimage of the marked image lattice,
enlarged by the kernel of the actual scaled projected-row map. Its least source
depth is an upper bound on a row denominator, not a lower bound or necessarily
the minimum physical clearing exponent. The same tested exponents work for all
allowed multifold twists. No independent supplier or aggregate cap is proved.
The retained final index theorem is not a proof input to these new bodies.
-/
noncomputable section
open Finset Module Parameters Submodule LevelPlaces.LevelForm
open scoped BigOperators Classical Pointwise

namespace Data
variable {P : Parameters} (D : Data P)

/-- The concrete marked image plus jet-clearing lattice maps to integral
physical rows at the retained scale, for every allowed multifold twist. -/
theorem m48_marked_physical_integral {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (ϑ : D.MFoldTwist) (hQ : p.Coprime ϑ.levelNorm) (s : D.G)
    {φ : D.ramifiedColumns}
    (hφ : (φ : D.Column) ∈ Data.integralColumns.map
        ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
      (p : embValRing)^D.jetCeil p • Data.integralColumns) :
    D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) ∈ integralForms ι := by
  choose Ψ G S using D.seesaw.choose_spec
  have hsmall := D.isSmallNonsplit_of_mem_scale hp
  have := D.hasLogUpper_of_le_of_nonneg hsmall.1.le
  have hL : 1 ≤ D.loss p :=
    (D.le_of_hasLogBound (F := 1)).trans (D.le_loss p)
  let β : ℤ := ⌈D.gain p - 3 * D.loss p⌉
  have hβ : (β : ℝ) < D.gain p - 3 * D.loss p + 1 :=
    Int.ceil_lt_add_one _
  have k {v : D.Column} {c : ℝ}
      (hg : GaugeLe 1 (p ^ c) (D.Bμ ϑ.toTwist (Ψ ϑ.toTwist) v))
      (hc : c ≤ -(β : ℝ)) :
      (p : ℂ)^(-β) • D.Bμ ϑ.toTwist (Ψ ϑ.toTwist) v ∈
        integralFormsAt ⊤ 1 := by
    refine ⟨⟨⟩, fun g => ?_⟩
    erw [weylGauge_smul]
    grw [hg g, hc] <;> simp [norm_p_eq_inv, Real.rpow_neg, NeZero.one_le, NeZero.ne]
  have hb : (p : ℂ)^(-β) • D.Bμ ϑ.toTwist (Ψ ϑ.toTwist) (φ : D.Column)
      ∈ integralFormsAt ⊤ 1 := by
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, heq⟩ := Submodule.mem_sup.1 hφ
    rw [← heq]
    simpa using!
      add_mem (k ((G ϑ.toTwist).gaugeLe_Bmu_of_isMarked hQ hu hΛ) (by linarith))
        (k ((G ϑ.toTwist).gaugeLe_pow_jetCeil_smul hQ hv hsmall) (by linarith))
  change D.Θ ϑ ((q : ℂ) • D.projectedPoincare s φ) ∈ integralForms ι
  rw [(D.Θ ϑ).map_smul]
  refine goodProjTranslate_mem_integralForms (D := D) (ϑ := ϑ)
    (a := (q : ℂ)) (z := D.poincare (D.scaledInclusion φ)) ι ?_ s
  intro g
  erw [weylGauge_smul, congr($(S ϑ.toTwist φ).1 g)]
  simpa [β, vq, Data.retainedScaleExponent, Data.allowedLoss, hp,
    weylGauge_smul, ← Int.floor_neg] using hb.2 g

/-- Least depth in the concrete source lattice modulo the actual physical
kernel. Its existence uses the jet summand; its physical clearing follows
from the marked gauges. The exponent is chosen before the multifold twist. -/
theorem m48_marked_physical_depth {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsFullMark Λ)
    {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p)
    (s : D.G) (φ : D.ramifiedColumns)
    (hφ : (φ : D.Column) ∈ (Data.integralColumns (D := D) :
      Submodule embValRing D.Column)) :
    let S : Submodule embValRing D.Column :=
      Data.integralColumns.map ((Λ.attach.toList.map hΛ.1.markOperator).prod ^ D.m) ⊔
        (p : embValRing)^D.jetCeil p • Data.integralColumns
    let K := S.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)
    let f := (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)
    ∃ e : ℕ, e ≤ D.jetCeil p ∧ (p : embValRing)^e • φ ∈ K ⊔ f.ker ∧
      (∀ j < e, (p : embValRing)^j • φ ∉ K ⊔ f.ker) ∧
      ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        D.Θ ϑ ((p : embValRing)^e • (((q : ℂ) • D.projectedPoincare s) φ))
          ∈ integralForms ι := by
  intro S K f
  let L : Submodule embValRing D.ramifiedColumns := K ⊔ f.ker
  have hj : (p : embValRing)^D.jetCeil p • φ ∈ L := by
    apply (show K ≤ L from le_sup_left)
    change (p : embValRing)^D.jetCeil p • (φ : D.Column) ∈ S
    exact (show (p : embValRing)^D.jetCeil p • Data.integralColumns ≤ S
      from le_sup_right) ⟨(φ : D.Column), hφ, rfl⟩
  have hex : ∃ e : ℕ, (p : embValRing)^e • φ ∈ L := ⟨D.jetCeil p, hj⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hj, Nat.find_spec hex, ?_, ?_⟩
  · intro j hje
    exact Nat.find_min hex hje
  · intro ϑ hQ
    let N := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)
    have hK : K ≤ N.comap f := by
      intro ψ hψ
      change D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) ψ) ∈ integralForms ι
      exact D.m48_marked_physical_integral ι hp hΛ vq ϑ hQ s hψ
    have hker : f.ker ≤ N.comap f := by
      intro ψ hψ
      change f ψ ∈ N
      rw [LinearMap.mem_ker.mp hψ]
      exact N.zero_mem
    have h := (sup_le hK hker) (Nat.find_spec hex)
    change D.Θ ϑ (f ((p : embValRing)^(Nat.find hex) • φ)) ∈ integralForms ι at h
    change D.Θ ϑ ((p : embValRing)^(Nat.find hex) • f φ) ∈ integralForms ι
    simpa only [map_smul] using h

/-- Each original caller row receives a source-derived exponent before any
multifold twist. At unmarked-scale primes the proved exponent is zero. -/
private theorem m48_family_source_depths {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2
      (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    ∃ v : Fin n → ℕ, (∀ i, v i ≤ D.jetCeil p) ∧
      ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ i, D.Θ ϑ ((p : embValRing)^(v i) • y i) ∈ integralForms ι := by
  by_cases hu : D.isUnmarkedScalePrime p
  · refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
    intro ϑ hQ i
    obtain ⟨s, _, φ, hφ, he⟩ := hy i
    rw [← he]
    simpa only [pow_zero, one_smul] using
      D.projected_integral_of_unmarked_scale ι (D.isSmallNonsplit_of_mem_scale hp)
        (by simpa only [hybridScaleExponent, if_pos hu] using vq) ϑ hQ s hφ
  · have hs : D.IsServed p := by
      by_contra hn
      exact hu (D.isUnmarkedScalePrime_of_not_served hp hn)
    obtain ⟨Λ, hΛ⟩ := D.exists_isMarked (D.isSmallNonsplit_of_mem_scale hp).1 hs
    have vqr : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.retainedScaleExponent p := by
      simpa only [hybridScaleExponent, if_neg hu] using vq
    have H (i : Fin n) : ∃ e : ℕ, e ≤ D.jetCeil p ∧
        ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
          D.Θ ϑ ((p : embValRing)^e • y i) ∈ integralForms ι := by
      obtain ⟨s, _, φ, hφ, he⟩ := hy i
      obtain ⟨e, hejet, _, _, hclear⟩ :=
        D.m48_marked_physical_depth ι hp hΛ vqr s φ (hφ p)
      refine ⟨e, hejet, ?_⟩
      intro ϑ hQ
      rw [← he]
      exact hclear ϑ hQ
    choose v hv hc using H
    exact ⟨v, hv, fun ϑ hQ i => hc i ϑ hQ⟩

private lemma m48_prime_power_logprice {p : ℕ} [hp : Fact p.Prime]
    (ι : PadicPlace p) (e : ℕ) :
    Real.exp (-(e : ℝ) * Real.log (p : ℝ)) =
      ‖ιₚ ((p : embValRing)^e)‖ := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp0]
  simp [norm_p_eq_inv, inv_pow]

/-- An actual source-derived price for every finite physical caller family.
The exponents are uniform in the allowed twists. Quotient pivots and clearing
matrices may depend on the twist. No total selected-budget bound is asserted. -/
theorem m48_marked_family_pivot_matrix {p : ℕ} [Fact p.Prime] (ι : PadicPlace p)
    (hp : p ∈ D.nonsplitPrimes) {q : ℚ}
    (vq : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ D.hybridScaleExponent p)
    (t : Finset D.G) {n : ℕ} (y : Fin n → D.rows)
    (hy : ∀ i, y i ∈ Set.image2
      (fun s φ => ((q : ℂ) • D.projectedPoincare s) φ)
      (↑t : Set D.G) D.integralRamified) :
    ∃ v : Fin n → ℕ, (∀ i, v i ≤ D.jetCeil p) ∧
      (∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∀ i, D.Θ ϑ ((p : embValRing)^(v i) • y i) ∈ integralForms ι) ∧
      ∀ (ϑ : D.MFoldTwist), p.Coprime ϑ.levelNorm →
        ∃ J : Finset (Fin n),
          (∀ i ∈ J, D.Θ ϑ (y i) ∉ integralForms ι) ∧
          LinearIndependent ℂ (fun j : J => y j) ∧
          ∃ A : Matrix (Fin n) (Fin n) embValRing,
            A.det = (p : embValRing)^(∑ j : J, min (v j) (D.m48ProjectedClearance p)) ∧
            Real.exp (-((∑ j : J, min (v j) (D.m48ProjectedClearance p) : ℕ) : ℝ)
              * Real.log (p : ℝ)) ≤ ‖ιₚ A.det‖ ∧
            ∀ i, D.Θ ϑ (∑ k, A i k • y k) ∈ integralForms ι := by
  obtain ⟨v, hv, hc⟩ := D.m48_family_source_depths ι hp vq t y hy
  refine ⟨v, hv, hc, ?_⟩
  intro ϑ hQ
  obtain ⟨J, hJ, hli, mat⟩ := D.m48_projected_family_pivots ι hp vq ϑ hQ t y hy
  obtain ⟨A, hd, hrows⟩ := mat (fun j => v j) (fun j _ => hc ϑ hQ j)
  refine ⟨J, hJ, hli, A, hd, ?_, hrows⟩
  rw [hd]
  exact (m48_prime_power_logprice ι _).le

end Data
