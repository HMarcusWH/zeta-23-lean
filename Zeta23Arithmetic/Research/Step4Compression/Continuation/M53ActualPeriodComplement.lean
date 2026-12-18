/-
M53 candidate, not compiled. Raw period-to-coefficient conversion, local
Weyl tests and Archimedean dual pairing adapt source fragments of
Levent Alpöge / Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
The retained period climb, end-period integrality, end-period norm and
short-grid spanning statements remain actual dependencies. Selection
before normalization and the nonzero scalar test are the new deduction.
No old crude_rows, short_forms, integral_forms_long, or terminal value.
This source is NOT admitted under a strict mechanism-level cut.
-/
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M53PeriodCore
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M49FixedCompletion
import Zeta23Arithmetic.New.Exchange.CrudeRows

noncomputable section
open Fintype Function Matrix MeasureTheory Real Space Submodule Data Parameters
open Module LinearMap LevelPlaces.LevelForm
open scoped Matrix BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation
variable {P : Parameters}

set_option maxHeartbeats 16000000 in
/-- The nonempty quotient is filled by raw grid generators selected first.
Only those generators are normalized and tested. This is a candidate
reconstruction of the actual source, not a proof of the retained grid
or local arithmetic mechanisms. -/
theorem m53_selected_period_completion (D : Data P) (n : ℕ)
    (y : Fin n → D.rows) (V δ : ℝ)
    (hi : LinearIndependent ℂ y) (hn : n < D.rowDim)
    (hI : D.IndexLe y δ) (hy : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) :
    Nonempty (M49FixedCompletion D n y V δ) := by
  classical
  -- Fix all period data before selecting a complement or local embeddings.
  choose Λ q g α r R J using D.exists_isTidy_integral_eq_gridPeriod
  choose N hN hNsize B using D.exists_mul_endPeriod_mem_embValRing
  choose c hc H using D.gridPeriod_climb le_rfl
  choose Φ hΦ H using H _ Λ q
  choose A L l m o using
    exists_dual_pairing_of_isHCParam D.isHCParam_Y ((D.endWeightData false).2.2.2 0 bot_le)
  choose β₀ H using H _ (D.gridPeriod_eq_endPeriod Φ) g
  simp_rw [H] at J
  let β := α * β₀
  choose a b _ using boxes_endWeightData_le (D := D)
  let e := (D.gridSpace 0 ..).algFormEquiv ((D.endWeightData true).2.2.2 0 bot_le)
    (principalLevel _ D.gridLevelGen)
  let S := {φ : D.gridLevelForms D.m | IsShort (exp (D.x^99*D.b^2)) (e.symm φ).1}
  have hS : span ℂ S = ⊤ := by
    -- Rewrite in the space of e, so the level, weight and determinant
    -- character are fixed before the two numerical obligations are solved.
    symm
    erw [← e.range, e.range_eq_map, ← span_isShort_eq_top (B := (D.x^99*D.b^2).exp)
      (D.classAut_eq_bot_of_le_chosenLevel (D.principalLevel_le_chosenLevel
        D.piGBar_dvd_gridLevelGen) (a true zero_le)) P.cycloConductor_mem_different
      (by grw [b, a] <;> simp)
      (by grw [shortBasisConst, a true zero_le]; exact le_exp_of_log_le D.le_of_hasLogBound),
      Submodule.map_span, e.image_eq_preimage_symm] <;> rfl
  let F := (D.goodProjTranslate 1).comp r
  have hF : F.range = ⊤ := by
    dsimp [F]
    rw [LinearMap.range_comp_of_range_eq_top _ R]
    simp [range_smul,NeZero.ne,Module.End.one_eq_id] <;> rfl
  obtain ⟨k,z,hz,hiz,hdim⟩ := exists_extend_basis_of_span_eq_top hi
    (m53_span_image_top F S hS hF)
  choose φ hφ hφeq using hz
  have hdimRows : D.rowDim = n + k := hdim
  have hk : 0 < k := by
    rw [hdimRows] at hn
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  -- The raw coefficient identity is the retained class-integral-to-delta
  -- evaluation, before the choice of any inverse of beta.
  let ξ ϑ x v : levelSpace (algFormRep (D.endWeightData false).1 (endDetExp false 0))
      (levelY ϑ D.m) := deltaForm _ _ 1 x v
  let Ξ ϑ x v := (D.endToAlgForm false).symm (ξ ϑ x v).1
  have h' ϑ x v : D.endToAlgForm _ (Ξ ϑ x v) = _ := (endToAlgForm ..).4 _
  have E ϑ x v (φ : D.gridLevelForms _) : FixedByEndLevels ϑ (·.rec (Ξ ϑ x v) φ.1) := Bool.rec
    (h' .. ▸ levelSpace_anti (Subgroup.map_mono fun k b ↦ funext fun i ↦ by simpa using!
      (congrArg (·.1.map (modulusResidue _ (places_levelModulus.ge ⟨i,rfl⟩))) b)) (ξ ..).2)
    (levelSpace_anti (endLevel_le_principalLevel ..) (e.symm φ).2)
  let ν : ℂ := card (WeylIndex (D.Y D.m) D.columnsY)
  have hν : ν ≠ 0 := by
    dsimp only [ν]
    exact_mod_cast (Fintype.card_ne_zero (α := WeylIndex (D.Y D.m) D.columnsY))
  -- Isolate the scalar cancellation from the dependent class-sum terms.
  have cancel (I a t d : ℂ) (hI : I ≠ 0)
      (he : I * ((ν * I)⁻¹ * a) = β * (t / d)) : a = ν * (β / d) * t := by
    calc
      a = ν * (I * ((ν * I)⁻¹ * a)) := by field_simp [hν, hI] <;> ring
      _ = ν * (β * (t / d)) := by rw [he]
      _ = ν * (β / d) * t := by simp only [div_eq_mul_inv]; ring
  have raw (ϑ : D.MFoldTwist) x v (φ : D.gridLevelForms D.m) :
      v ⬝ᵥ A.map (↑) *ᵥ (D.ι ϑ (r φ)).1 x =
      ν * (β/(c ϑ:ℂ)) * endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1) := by
    obtain ⟨p,q⟩ := J ϑ (Ξ ϑ x v) φ, ((D.iotaAtLevel ϑ (r φ)).algFormRep_eq_self_of_mem (k := ·))
    erw [← ofAlgForm_toAlgForm D.isHCParam_Y (liftChainY _ _ _),
      integral_mul_eq_classIntegral D.isHCParam_Y (D.levelY ϑ _) (isAutomorphic_algFormCoeff _) _
      (l _ _), classIntegral_eq_classSum, classSum_deltaForm fun _ ↦ .mk' (· ⬝ᵥ _) (by simp)] at p
    · refine cancel (stdLevelIndex (D.levelY ϑ D.m) : ℂ) _ _ (c ϑ : ℂ) (by simp) ?_
      exact p.trans (mul_assoc α β₀ _).symm
    · intros; rw [levelSpace_smoothFormRep_apply (χ := 1) (by simpa)]; simpa using! L ..
    · intro _ h g; simpa using! congr($((ξ ..).2 ⟨_,h⟩).1 g ⬝ᵥ _ *ᵥ $(q _ h).1 g)
  -- The scaled left inverse of A and a single nonzero selected generator
  -- exclude beta=0. No unconditional division or chosen Associated unit.
  let h : ℂ := hookNumber (D.endWeightData false).1 (rankAt (D.Y D.m))
  have hh : h ≠ 0 := by dsimp [h]; simp
  have hβ : β ≠ 0 := by
    intro hb
    let i : Fin k := ⟨0,hk⟩
    have hrzero : r (φ i) = 0 := by
      apply D.iotaAtLevel_injective 1
      rw [map_zero]
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change (D.ι .one (r (φ i))).1 x = 0
      refine m53_dual_test_separates (A.map (↑)) (m.choose.map (↑)) h hh m.choose_spec _ ?_
      intro v
      simpa only [hb, zero_div, mul_zero, zero_mul] using! raw 1 x v (φ i)
    have hz0 : z i = 0 := by
      rw [← hφeq i]
      simp [F, hrzero] <;> rfl
    exact hiz.ne_zero (Sum.inr i) hz0
  let scale : ℂ := h*(N:ℂ)*(c 1:ℂ)/(β*ν)
  have hscale : scale ≠ 0 := by dsimp [scale]; simp [hh,hN,hβ,hν]
  let ψ : Fin k → D.principalForms (D.spaceY 0) := fun i => scale • r (φ i)
  let z' : Fin k → D.rows := fun i => scale • z i
  have hz' : ∀ i, D.goodProjTranslate 1 (ψ i) = z' i := by
    intro i
    simp only [ψ,z',map_smul]
    exact congrArg (scale • ·) (hφeq i)
  have ht (ϑ : D.MFoldTwist) x v (φ : D.gridLevelForms D.m) : v ⬝ᵥ A.map (↑) *ᵥ
      (((c ϑ/c 1:ℂ) • D.ι ϑ (scale • r φ)).1 x) =
      h*((N:ℂ)*endPeriod (Φ ϑ) (·.rec (Ξ ϑ x v) φ.1)) := by
    have H := m53_normalized_coefficient _ _ (c ϑ:ℂ) (c 1:ℂ) β ν h (N:ℂ)
      (by simp) (by simp) hβ hν (raw ϑ x v φ)
    simpa [scale,map_smul,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,mul_assoc] using H
  -- Local integrality on the selected raw inputs. This test passage uses
  -- the retained Weyl gauge theorem and the integer left inverse, with
  -- the hook cancelled only after applying that inverse.
  have hint : ∀ (i : Fin k) (ϑ : D.MFoldTwist) p [Fact p.Prime] ι,
      p.Coprime ϑ.levelNorm → (c ϑ/c 1:ℂ) • D.iotaAtLevel ϑ (ψ i) ∈
        integralForms (l:=p) ι := by
    intro i ϑ p _ ι q
    have hs : IsShort (exp (D.x^99*D.b^2)) (e.symm (φ i)).1 := hφ i
    refine weylGauge_le_one_of_integralAbove _ fun x hx j ↦ ?_
    have hleft := (congrFun (m.choose_spec (((c ϑ / c 1 : ℂ) • D.ι ϑ (ψ i)).1 x)) j).symm
    have htest := ht ϑ x (fun l ↦ (m.choose j l : ℂ)) (φ i)
    have he := hleft.trans htest
    have hcancel := mul_left_cancel₀ hh he
    -- Preserve the literal local test and the single N. Do not equate
    -- valuations at j and j composed with conjugation.
    -- Resolve the level and its instances on Y before transporting the
    -- bound to the definitionally equal false grid index.
    have hδ (g : Gf D.E (D.Y D.m)) :
        weylGauge (D.endWeightData false).1 (endDetExp false 0) g
          ((ξ ϑ x (fun l ↦ (m.choose j l : ℂ))).1.1 g) ≤ 1 := by
      refine (weylGauge_deltaForm_le (n := D.Y D.m) (K := D.levelY ϑ D.m)
        (χ := 1) (p := p) (by simp)).trans ?_
      exact (weylGauge_le_one_iff _ hx).2 (fun l ↦ by simp [IsUltrametricDist.norm_intCast_le_one])
    exact congr($hcancel ∈ embValRing).mpr (B (hΦ ϑ) (E ϑ x _ (φ i)) q
      (Bool.rec (fun y ↦ h' .. ▸ hδ y)
        (by simpa using! hs.1 p ·)))
  -- Retained dual-isometry self-test, with the original safe output
  -- bound for M49 compatibility. The sharper numerical bound is proved
  -- on paper in the report; it is not claimed as an elaborated source root.
  have hnorm : ∀ (i : Fin k) (σ : ℂ ≃+* ℂ) x,
      weylNormSq (σ ∘ (D.ι .one (ψ i)).1 x) ≤ exp (D.x₁^2*D.b^2) := by
    intro i σ x
    have hs : IsShort (exp (D.x^99*D.b^2)) (e.symm (φ i)).1 := hφ i
    refine (o _).elim fun w ⟨u,v⟩ ↦ u ▸ ?_
    have hs' := D.endPeriod_le (hΦ 1) (E 1 x (σ.symm ∘ w) (φ i)) σ
      (B := (ite · (D.x^99*D.b^2).exp (weylNormSq w)))
      (Bool.rec (fun _ ↦ h' .. ▸ (weylNormSq_deltaForm_le (by simp) ..).trans
        (by simp [D.classAut_eq_bot_of_le_chosenLevel (levelY_le_chosenLevel ..) (a false zero_le),comp_def])) (hs.2 σ))
    have he := congr(‖$((PolyRep.coe_weylNormSq w).trans ((v w).symm.trans (.trans
      (by simp [dotProduct,mulVec]; rfl) congr(σ $(ht 1 x (σ.symm ∘ w) (φ i))))))‖).le
    simp [h,ψ,abs_of_nonneg,← mul_assoc,le_of_lt] at he hs'
    nth_grw 1 [hookNumber_le (by exact b false zero_le),hs',hNsize,← mul_assoc,
      ← mul_assoc,mul_right_comm] at he
    exact (sqrt_le_iff.1 (div_sqrt ▸ div_le_of_le_mul₀ (by simp) (by positivity) he)).2.trans
      (le_exp_of_log_le (by simpa [log_mul,← exp_half,NeZero.ne] using D.le_of_hasLogBound))
  obtain ⟨θ,hfit⟩ := exists_isFitFamily D
  obtain ⟨eLoss,heLoss,hindex⟩ := hI
  exact ⟨{
    k := k
    z := z'
    period := c
    period_cost := hc
    generator := ψ
    generator_eq := hz'
    generator_integral := hint
    generator_norm := hnorm
    θ := θ
    fit := hfit
    e := eLoss
    sum_e := heLoss
    prefix_index := hindex
    independent := m53_scale_append y z scale hscale hiz
    dim_eq := hdim
    prefix_cov := hy }⟩

end Zeta23Arithmetic.Research.Step4Compression.Continuation
