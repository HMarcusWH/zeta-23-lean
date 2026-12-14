import Zeta23Arithmetic.Research.Step4Compression.Continuation.M33VacuumSourceDefs

/-! M33 literal coset and multiplier joins. Source theorems attributed to
Levent Alpöge / Claude / Anthropic, Apache-2.0, lsernau/grh-lean at
72fead102f663d5c7a407964a13dc0cf9d977207. These proof bodies are new
receivers of the retained source identities, not new proofs of those
identities. Uncompiled. -/
noncomputable section
open Gf NumberField Matrix WeilData Space Subgroup GeneralLinearGroup
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]

/-- The exact even exponent avoids real-rpow and square-root conversions. -/
theorem m33_vacuum_even_index (k : ℕ) (b : AutChar E) (g : Gf E n) :
    ‖vacuumCoeff (2*k) b g‖ =
      (((((stdLattice E n).comap g.1.1.mulVecLin).relIndex (stdLattice E n)):ℝ)^k)⁻¹ := by
  simp only [vacuumCoeff,norm_inv,norm_mul,norm_pow,Circle.norm_coe,one_mul]
  rw [pow_mul,norm_finMultiplier_sq]

/-- The two index prices agree after inversion in the actual unitary group.
Do not require equality of the two local indices at each split place. -/
theorem m33_inverse_index_equal (g : Gf E n) :
    ((stdLattice E n).comap g.1.1.mulVecLin).relIndex (stdLattice E n) =
    ((stdLattice E n).comap (g⁻¹).1.1.mulVecLin).relIndex (stdLattice E n) := by
  have hh : ‖finMultiplier g‖ ^ 2 = ‖finMultiplier g⁻¹‖ ^ 2 := by
    rw [finMultiplier_inv]
    simp
  rw [norm_finMultiplier_sq,norm_finMultiplier_sq] at hh
  exact_mod_cast hh

/-- The chosen representative really represents the given left coset.
On A its local component equals that of the original quotient representative. -/
theorem m33_cosetRep_mk (A : Set (FinPlace E)) (γ : Gf E n ⧸ localLevel n A) :
    ((cosetRep γ).1 : Gf E n ⧸ localLevel n A) = γ := by
  calc
    _ = (γ.out : Gf E n ⧸ localLevel n A) := by
      apply QuotientGroup.eq.mpr
      rw [mem_localLevel]
      intro w hw
      have hclosure : w ∈ A.conjClosure := by aesop
      simp [cosetRep,Gf.atPlace_componentOn,hclosure]
    _ = _ := Quotient.out_eq γ

theorem m33_local_coset_tuple_injective (A : Set (FinPlace E)) :
    Function.Injective (m33LocalCosetTuple (E:=E) (n:=n) A) := by
  intro γ γ' h
  have hK : (cosetRep γ).1⁻¹*(cosetRep γ').1 ∈ Kf E n := by
    rw [mem_Kf_iff]
    intro w
    have hh := QuotientGroup.eq.mp (congrFun h w)
    simpa [m33LocalCosetTuple,map_mul,map_inv] using hh
  have hA : (cosetRep γ).1⁻¹*(cosetRep γ').1 ∈ localLevel n A := by
    rw [mem_localLevel]
    intro w hw
    exact (mem_Kf_iff.mp hK) w
  exact (m33_cosetRep_mk A γ).symm.trans
    ((QuotientGroup.eq.mpr hA).trans (m33_cosetRep_mk A γ'))

/-- The identity representative is integral everywhere, even when the
chosen representative is not literally the group identity. -/
theorem m33_identity_rep_mem_Kf (A : Set (FinPlace E)) :
    (cosetRep ((1:Gf E n) : Gf E n ⧸ localLevel n A)).1 ∈ Kf E n := by
  let γ0 := ((1:Gf E n) : Gf E n ⧸ localLevel n A)
  have hA : (cosetRep γ0).1 ∈ localLevel n A := by
    have hh := QuotientGroup.eq.mp (m33_cosetRep_mk A γ0).symm
    simpa [γ0] using hh
  exact (Gf.mem_Kf_iff_of_supportedOn (cosetRep γ0).2).2 (mem_localLevel.mp hA)

/-- In a coset sum supported away from S and its conjugates, the identity
representative is in the actual principal reduction level at chosen places
contained in S. It is not replaced by an arbitrary compact element. -/
theorem m33_identity_rep_levelOf {I : Type} (chosen : I → FinPlace E)
    (S : Set (FinPlace E)) (hchosen : Set.range chosen ⊆ S) :
    (cosetRep ((1:Gf E n) : Gf E n ⧸ localLevel n S.conjClosureᶜ)).1 ∈
      levelOf (n:=n) chosen ⊥ := by
  let A := S.conjClosureᶜ
  let γ0 := ((1:Gf E n) : Gf E n ⧸ localLevel n A)
  have hK := m33_identity_rep_mem_Kf (E:=E) (n:=n) A
  have ht : (cosetRep γ0).1 ∈ Gf.trivialOn n S := by
    rw [← Gf.supportedOn_compl]
    exact (cosetRep γ0).2
  have hc : (cosetRep γ0).1 ∈ Gf.trivialOn n (Set.range chosen) :=
    Gf.mem_trivialOn.mpr (fun w hw => Gf.mem_trivialOn.mp ht w (hchosen hw))
  exact inf_trivialOn_le_levelOf ⟨hK,hc⟩

/-- The actual identity coefficient has unit absolute value. -/
theorem m33_identity_vacuum_norm (A : Set (FinPlace E)) (M : ℕ) (b : AutChar E) :
    ‖vacuumCoeff M b (cosetRep ((1:Gf E n) : Gf E n ⧸ localLevel n A)).1‖ = 1 := by
  rw [vacuumCoeff,finMultiplier_eq_one_of_mem (m33_identity_rep_mem_Kf A)]
  simp [norm_mul,norm_inv,Circle.norm_coe]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
