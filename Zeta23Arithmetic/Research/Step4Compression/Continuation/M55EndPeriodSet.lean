/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Adaptation of Data.endPeriod_mem, GridFirstColumns.lean:146–201,
HMarcusWH/zeta-23-lean c96129d922b43a20e2a7bc4d795bb03dc84347e3,
blob 6b6ee0097669777289ce6d55633f88291429624d.
Original Alpöge / Claude / Anthropic, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207.
New generalization: replace the single norm ball by an arbitrary set
closed under zero and finite-order scalar multiplication. Preserve the
same equivariance and double-coset chain proof. Uncompiled, attributed.
-/
import Zeta23Arithmetic.New.Exchange.GridFirstColumns
import Zeta23Arithmetic.Research.Step4Compression.Continuation.M55FiniteEvaluationCore

seal Finset.univ Finset.sum Finset.prod
noncomputable section
open Finset Equiv Fintype Function Ideal MatMul Matrix MulAction LevelPlaces Pointwise Space Ideal.Quotient
open Zeta23Arithmetic.Research.Step4Compression.Continuation
namespace Data
variable {P} {D : Data P} {ϑ : D.MFoldTwist}

set_option maxHeartbeats 4000000 in
/-- Source-matched finite evaluation with the tidy support fixed first.
The terminal predicate need not be a norm inequality. Its input is the
actual coefficient of the selected tuple, not a free phase. -/
lemma m55_endPeriod_mem_labelled {n} {Λ : GridDatum ϑ} (hΛ : IsTidy n (D.path D.m) Λ) {y}
    (hy : FixedByEndLevels ϑ y) (S : ∀ _ _, _ → _ → Prop) (A : Set ℂ)
    (X : Type) (W : Finset X) (c : X → ℂ) (s : X → EdgeTuple ϑ)
    (e : ∀ f, Λ f = ∑ x ∈ W, c x * f (s x))
    (hs : ∀ x z, ∀ j < D.m, ∀ g h v, S z j g v →
      S z _ h ((endKernel ϑ z j).jetMatrix ((endKernel ϑ z j).ω (g,h)
        (@endDatum _ D ϑ x z j)) v))
    (hB : ∀ z g, S z 0 g ((D.endToAlgForm z (y z)).1 g))
    (hA : ∀ x ∈ W, ∀ {g v' v}, S _ _ g v' → S _ _ (endBlockPoint ϑ g) v →
      c x * D.endPairing v' v ∈ A) :
    endPeriod Λ y ∈ (W.card * ∏ z,
      ∏ j ∈ range (D.m + (!z).toNat), .card (StdClasses (endLevel ϑ z j))) • A := by
  -- Exact retained equivariance argument (source lines 154–172).
  have J (a : ∀ z j, endLevel ϑ z j) (e : (a ..).1 = U.block (D.gridDiagEquiv _) ((a ..).1, 1))
    (β β' : _ →ₗ[ℂ] _) : let F Φ := Λ fun x ↦ D.endPairing (β
      (TensorChain.pure (Φ x false) D.m)) (β' (TensorChain.pure (Φ x true) D.m))
    F (fun x z j ↦ (endKernel ϑ z j).ω (a z j, (a z _).1) (endDatum x z j)) = F endDatum := by
    choose u k f using (a · · |>.2)
    simp_rw [← f] at *
    let g (p : Node) := Pi.mulSingle (M := fun b ↦ GL (D.GridIndex p.1 p.2.1 b) _) _
      ((gridModulus ϑ).reductionK₀ (u ..)) p.2.2
    exact mul_left_cancel₀ (by simp [edgeCharProd, prod_eq_zero_iff, MulChar.apply_eq_zero_iff])
      (((hΛ.equivariant g ⟨by simpa [g] using (k · 0), fun j ↦ by
      obtain rfl | h := em (D.m = j) <;> simp [g, *]
      convert! (e ▸ map_block_eq_blockGL _ _ _ 1).2; simp⟩) _).symm.trans (by
      simpa [-prod_mul_distrib, fun z S ↦ TensorChain.pure_smul (g := fun j ↦ (endKernel ϑ z j).ω (u
        z j, (u z _).1) (endDatum (tupleAction g S) z j)) (endDatum S z) _ D.m fun _ _ ↦ Subtype.ext
        ((map_smul ..).trans (.trans (congrArg _ (by
        simp [vacuumDatum, ← modDatum_vacVector]; apply pairWeil_modDatum_single
        simp [tupleAction, g])) (smul_comm ..))),
        ← Pi.smul_def, -smul_eq_mul, edgeCharProd, legEdges, gridPath, g, prod_union, disjoint_left,
        mul_assoc, gridChar_det, edgeChar, division_def] using! mul_left_comm ..))
  have T z j h := D.classAut_eq_bot_of_le_chosenLevel ((endLevel_le_principalLevel ϑ z j).trans
    (D.principalLevel_le_chosenLevel piGBar_dvd_gridLevelGen)) (boxes_endWeightData_le z h).1
  choose B b using fun z ↦ exists_linear_chain_eq_pure (endKernel ϑ z) _ (D.endToAlgForm z (y z))
  erw [endPeriod, e, ← classIntegral_sum _ (.mulLeft <| c ·) 1 ?_ (by tauto)]
  simp [prod_range_succ, mul_nsmul, -Nat.card_eq_fintype_card]
  exact classIntegral_mem_nsmul (T _ _ .refl) (by
    rintro _ ⟨u, k, rfl⟩ g
    cases map_block_eq_blockGL (gridModulus ϑ).reduction (gridDiagEquiv ..) u 1
    convert J (Bool.rec (Pi.mulSingle _ ⟨u, by tauto⟩) (Pi.mulSingle _ ⟨_, ⟨_, ‹_›⟩, by simp_all
      [Modulus.reductionK₀, nodeLevel, m_eq_two_mul_varrho_add_two, Units.ext_iff, ← submatrix_map],
      rfl⟩)) _ (B _ g) (B _ (endBlockPoint ϑ g)) <;> simp [e, ← b, chain_equivariant, hy _,
      endBlockPoint, ← map_mul]) fun g ↦ IsJointlyInvariant.sum_chain_mem_nsmul (endKernel ϑ _)
    (L := (c · • D.endPairing.flip _)) (fun a _ ↦ by simpa [*] using
    (J (Bool.rec a 1) (by simp [*]) · _)) (T _ · ·.le) (hy _) _ (by tauto) (hB _) fun β h ↦
    IsJointlyInvariant.sum_chain_mem_nsmul (endKernel ϑ _) (L := (c · • D.endPairing _))
    (fun a _ ↦ by simpa [e] using J (Bool.rec 1 a) (by simp [*]) β) (T _ · ·.le) (hy _) _ (by tauto)
    (hB _) fun β' h' ↦ (sum_const A).le (Set.finsetSum_mem_finsetSum _ _ _ fun x a ↦ by
      -- The actual tidy coefficient is retained in the terminal test.
      simpa [smul_eq_mul] using hA x a (h x a) (h' x a))
  intro x; have η z := (endChain (s x) z D.m (y z)).2
  refine ⟨?_, (_ ⊓ Subgroup.comap ((U.block (gridDiagEquiv ..)).comp (.inl ..)) _).isOpen_mono
    (fun a x g ↦ ?_) (.and (η _).1 (.preimage_of_continuous (f :=
    (G.blockEmb (s := 1) Sum.elim_one_one.symm ⟨⟨1, ·⟩, 1⟩ |>.2)) (η _).1))⟩
  rintro _ ⟨γ, rfl⟩ _
  simpa [endBlockPoint, ← map_mul, ← block_embFin] using! congr($(((η _).2 ..).trans
    (stdSpace_weightRep_apply ..)) ⬝ᵥ _ *ᵥ $(((η _).2 (U.block _ (γ, 1)) (endBlockPoint ..)).trans
    (stdSpace_weightRep_apply ..))).trans (D.endBranching.2.1.choose_spec.1 ..)
  simpa [endBlockPoint, ← map_mul] using congr(D.endPairing $(x.1 g) $(x.2 (endBlockPoint ..)))

/-- The weaker phase-closed-set variant follows from the actual labelled support. -/
lemma m55_endPeriod_mem_set {n} {Λ : GridDatum ϑ} (hΛ : IsTidy n (D.path D.m) Λ) {y}
    (hy : FixedByEndLevels ϑ y) (S : ∀ _ _, _ → _ → Prop) (A : Set ℂ)
    (hs : ∀ x z, ∀ j < D.m, ∀ g h v, S z j g v →
      S z _ h ((endKernel ϑ z j).jetMatrix ((endKernel ϑ z j).ω (g,h)
        (@endDatum _ D ϑ x z j)) v))
    (hB : ∀ z g, S z 0 g ((D.endToAlgForm z (y z)).1 g))
    (hA : ∀ {g v' v}, S _ _ g v' → S _ _ (endBlockPoint ϑ g) v → D.endPairing v' v ∈ A)
    (hphase : ∀ w a : ℂ, M55Phase w → a ∈ A → w*a ∈ A) :
    ∃ N ≤ tupleBound ϑ ^ n, endPeriod Λ y ∈ (N * ∏ z,
      ∏ j ∈ range (D.m + (!z).toNat), .card (StdClasses (endLevel ϑ z j))) • A := by
  obtain ⟨X,W,c,s,hW,hc,e⟩ := hΛ.isShortSum
  refine ⟨W.card,hW,m55_endPeriod_mem_labelled hΛ hy S A X W c s e hs hB ?_⟩
  intro x _ g v' v hv' hv
  have hp : M55Phase (c x) := by
    by_cases hz : c x = 0
    · exact Or.inl hz
    · exact Or.inr (hc x hz).1
  exact hphase (c x) _ hp (hA hv' hv)

end Data
