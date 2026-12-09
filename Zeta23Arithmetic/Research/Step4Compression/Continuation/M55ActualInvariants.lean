/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Adapted source fragments from Alpöge / Claude / Anthropic,
lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
CrudeRows.lean:128–159 and 164–185 at pinned M39 head.
These are invariant certificates, not calls to the old period-bound roots.
They retain the primitive denominator, kernel-gauge and branching proofs.
The common step denominator is explicit in M55ExplicitClearing. This
adaptation is pending pinned replay; it retains the source integrality
mechanisms and does not infer a failure of the original metavariable.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55UniversalEndTrace
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55ExplicitClearing
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M54DualPriceCore
import Zeta23Arithmetic.New.Exchange.CrudeRows

noncomputable section
open Fintype Function Matrix MeasureTheory Real Space Submodule Data Parameters
open scoped BigOperators Pointwise
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P : Parameters} (D : Data P)

/-- Retain a single denominator before selecting any twist, input or local
embedding. Export the stage certificate rather than a completed integral. -/
lemma m55_local_invariant_supply : ∃ N : ℕ, N ≠ 0 ∧
    (N:ℝ) ≤ exp (D.x^99*D.b^2) ∧
    ∀ {ϑ : D.MFoldTwist} {y : ∀ _, _} {p : ℕ} [Fact p.Prime] [PadicPlace p],
      p.Coprime ϑ.levelNorm →
      (∀ z g, weylGauge _ (endDetExp z 0) g ((D.endToAlgForm z (y z)).1 g) ≤ 1) →
      ∃ S : D.M55StagePredicate, D.M55Invariant ϑ y S ∧
      ∀ {g v' v}, S false D.m g v' → S true D.m (endBlockPoint ϑ g) v →
        ‖ιₚ ((N:ℂ)*D.endPairing v' v)‖ ≤ 1 :=
  D.endBranching.2.1.elim fun L ⟨B,C,_⟩ ↦ by
    choose a b c using boxes_endWeightData_le
    use (∏ τ, (D.gProd ^ D.b₁ * D.N₁) ^ (D.m * (L τ).natAbs)) * (D.m55StepClearer ^ D.m) ^ 2,
      ?_, le_exp_of_log_le ?_, fun q k ↦
      ⟨(fun z j g v ↦ weylGauge _ (D.endDetExp z j) g (((D.m55StepClearer : ℂ) • ·)^[j] v) ≤ 1),
      ⟨k,fun _ _ _ j g h v ↦ .trans (by
        simpa [endKernel] using P.mem_raises_of_dvd (endDatum ..)
          (P.smul_vacuumDatum_mem_standardData norm_mul_gProd_pow_mem_modulus (by
            simp [ite_mem]) q) embValRing.one_mem (D.m55_step_clearer_dvd _ j) g h ((_ : ℂ) • v))⟩,fun {g _ _} a b ↦ ?_⟩
    iterate 2 simp [m55StepClearer, log_prod, log_mul, NeZero.ne, Finset.prod_eq_zero_iff, -Nat.cast_natAbs]
    grw [C, b, c] <;> simp; simpa using D.le_of_hasLogBound
    erw [Nat.cast_mul, mul_assoc, Nat.cast_pow, sq, ← smul_eq_mul (_ * _), mul_smul, ← map_smul,
      ← D.endPairing.map_smul₂, map_mul, ιₚ.map_dotProduct, Nat.cast_pow]
    simp only [map_natCast, comp_def, ιₚ.map_mulVec, smul_iterate, mulVecLin_apply, weylGauge,
      ← map_inv, Matrix.map_map, map_intCast, endBlockPoint,
      pi_norm_le_iff_of_nonneg one_pos.le] at a b ⊢
    rw [← (Units.inv_mul_eq_iff_eq_mul _).2 (B _ _ _ g⁻¹ ..), ← mul_assoc, Nat.cast_prod,
      ← Finset.prod_inv_distrib, Units.coe_prod, ← Finset.prod_mul_distrib]
    refine NormedField.valuation.integer.mul_mem (prod_mem fun τ _ ↦ ?_) (sum_mem fun _ _ ↦
      mul_mem (a _) (sum_mem fun _ _ ↦ mul_mem (by simp) (b _)))
    obtain ⟨u,n,e | e⟩ := mul_mem (((gridModulus ‹_›).generator_spec.2.2 _).1
      ((Modulus.reduction_eq_zero_iff _).2 (Ideal.mem_map_of_mem _ norm_mul_gProd_pow_mem_modulus)))
      (mul_mem (star_mem_Ô (mul_mem (Modulus.generator_spec _).1
      P.N₁_mul_α_mem)) P.inv_α_mem), (L τ).eq_nat_or_neg <;> [skip; apply star_mem_Ô at u] <;>
      use (norm_adeleExtension_le_one ((ιₚ.comp _).comp _) (pow_mem u (D.m * n))).trans_eq'
      (by simp [Modulus.flipScalar, e, scalarFin, coe_divStar, WeilData.α, ← inv_pow,
      adeleExtension_star, q.norm_natCast_eq_one, -Nat.cast_prod]; ring)

/-- The box-price bound pays the branching constant, not just the hook. -/
theorem m55_branching_price : let L : ℕ := D.b₁*D.r^4
    ((L:ℝ)^L)^3 ≤ exp (D.x^99*D.b^2) := by
  let L : ℕ := D.b₁*D.r^4
  have hL : 0<L := by
    have h : 1≤L := by dsimp [L]; exact D.nat_le_of_hasLogBound
    omega
  have hx : 2≤D.x := D.le_of_hasLogBound
  have hbox : (L:ℝ)≤D.b*D.x^21 := by dsimp [L]; exact D.le_of_hasLogBound
  have hX : 0≤D.logX := Real.one_le_exp_iff.mp (show 1≤exp D.logX by change 1≤D.x; linarith)
  have hclock : (1000000000000:ℝ)*D.logX≤D.logB := by
    linarith [D.scale.2.2.1,D.scale.2.2.2.1]
  have hlog : Real.log (L:ℝ)≤2*D.b := calc
    _ ≤ Real.log (D.b*D.x^21) := Real.log_le_log (by exact_mod_cast hL) hbox
    _ = D.logB+21*D.logX := by
      rw [Real.log_mul (Real.exp_ne_zero _) (by positivity),Real.log_pow]
      simp [Data.b,Data.x]
    _ ≤ 2*D.logB := by linarith only [hX,hclock]
    _ ≤ 2*D.b := by linarith [Real.add_one_le_exp D.logB]
  exact m54_hook_bound L _ D.x D.b hL hx (Real.exp_pos _) le_rfl hbox hlog

/-- Actual trivial-twist stage invariant and terminal factor; the number of
terms is not part of this certificate. It can be applied to an old trace. -/
theorem m55_arch_invariant_supply {y : ∀ _, _} (σ : ℂ ≃+* ℂ) (B : Bool → ℝ)
    (k : ∀ z g, weylNormSq (σ ∘ (D.endToAlgForm z (y z)).1 g) ≤ B z) :
    ∃ S : D.M55StagePredicate, D.M55Invariant 1 y S ∧
    ∀ {g v' v}, S false D.m g v' → S true D.m (endBlockPoint 1 g) v →
      ‖σ (D.endPairing v' v)‖ ≤ (exp (D.x^99*D.b^2))^(2*D.m+1)*√(B false)*√(B true) := by
  choose a b _ using boxes_endWeightData_le (D:=D)
  let G := (D.x^99*D.b^2).exp
  let L : ℕ := D.b₁*D.r^4
  let S : D.M55StagePredicate := fun z j _ v ↦ √(weylNormSq (σ ∘ v)) ≤ G ^ j * √(B z)
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · intro z g
    simpa [S] using Real.sqrt_le_sqrt (k z g)
  · intro x z j o g h v u
    have k := ((D.endWeightData z).2.2.1 j).1
    exact ((P.norm_jet_le_of_isAdmissibleComb
      (P.isAdmissibleComb_vacuumDatum 1 (by simp [apply_ite, ite_le_one])) ..).2 1 k v).trans (by
      rcases D.hasLogUpper_of_le (a z o), D.hasLogUpper_of_le (a z o.le)
      simp_rw [S] at u ⊢
      simp_rw [Finset.sum_range, ← sum_prod_type']
      grw [pow_succ' G, mul_assoc G, le_abs_self (log (_ / _)), le_exp_log (_ * 1), ← exp_add,
        (Finset.single_le_sum (by simp) (by simp)).trans
        (k.1.sum_diagramWeight_eq_boxes.trans_le (b z o))]
      gcongr; simpa [G, card_𝔪, prod_q_chosenPlace, twist_one_spec] using D.le_of_hasLogBound)
  · intro g v' v hu hv
    have hm := D.endBranching.2.1.choose_spec.2.2 L (b _ le_rfl) (σ ∘ v') (σ ∘ v)
    have heq : σ (D.endPairing v' v) =
        (σ ∘ v') ⬝ᵥ D.endBranching.1.map (↑) *ᵥ (σ ∘ v) := by
      simpa [entrywise] using m54_int_bilinear_map D.endBranching.1 σ v' v
    have hB : ((L:ℝ)^L)^3 ≤ G := D.m55_branching_price
    change √(weylNormSq (σ ∘ v')) ≤ G^D.m*√(B false) at hu
    change √(weylNormSq (σ ∘ v)) ≤ G^D.m*√(B true) at hv
    calc
      _ ≤ ((L:ℝ)^L)^3 * √(weylNormSq (σ ∘ v')) * √(weylNormSq (σ ∘ v)) := by
        rw [heq]; simpa [Nat.cast_pow] using hm
      _ ≤ G*(G^D.m*√(B false))*(G^D.m*√(B true)) := by gcongr
      _ = G^(2*D.m+1)*√(B false)*√(B true) := by
        rw [show 2*D.m+1 = D.m+D.m+1 by omega,pow_succ,pow_add]
        ring

end Data
