import Zeta23Arithmetic.Research.Step4Compression.Continuation.M34SaturationCoreDefs
import Zeta23Arithmetic.Lib.Weil.Construction.FiniteMultiplier
import Zeta23Arithmetic.Lib.General.LinearAlgebra.ColumnLattices
import Mathlib.Tactic.NoncommRing

/-! M34 saturation and finite determinant-product receiver. Retained source identities come from
Alpöge / Claude / Anthropic, Apache-2.0, lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207. -/
noncomputable section
attribute [local instance] Classical.propDecidable
open Matrix NumberField Module GeneralLinearGroup Valued WithZero WeilData
namespace Zeta23Arithmetic.Research.Step4Compression.Continuation

section Sat
variable {K n : Type} [Field K] [Fintype n] (O : Subring K)

lemma m34_sat_diagonal (d : n → Kˣ)
    (hd : ∀ i, (d i).1 ∈ O ∨ ((d i)⁻¹).1 ∈ O) :
    Sat O.matrix (diagGL d) (diagGL (fun i => m34SatUnit O (d i))) := by
  classical
  let u := diagGL (fun i => m34SatUnit O (d i))
  let L : Matrix n n K := diagonal (fun i => if (d i).1 ∈ O then 1 else 0)
  let M : Matrix n n K := diagonal (fun i => if (d i).1 ∈ O then 0 else 1)
  change Sat O.matrix (diagGL d) u
  refine ⟨?_,?_,L,?_,M,?_,?_⟩
  · change ∀ i j, u.1 i j ∈ O
    intro i j
    by_cases hij : i=j
    · subst j
      by_cases h : (d i).1 ∈ O
      · simp [u,m34SatUnit,h,Matrix.diagonal_apply]
      · simpa [u,m34SatUnit,h,Matrix.diagonal_apply] using (hd i).resolve_left h
    · simp [u,Matrix.diagonal_apply,hij]
  · change ∀ i j, ((diagGL d).1*u.1) i j ∈ O
    rw [← Units.val_mul,← map_mul]
    intro i j
    by_cases hij : i=j
    · subst j
      by_cases h : (d i).1 ∈ O
      · simpa [u,m34SatUnit,h,Matrix.diagonal_apply] using h
      · simp [u,m34SatUnit,h,Matrix.diagonal_apply]
    · simp [u,Matrix.diagonal_apply,hij]
  · change ∀ i j, L i j ∈ O
    intro i j
    simp only [L,Matrix.diagonal_apply]
    split_ifs <;> simp
  · change ∀ i j, M i j ∈ O
    intro i j
    simp only [M,Matrix.diagonal_apply]
    split_ifs <;> simp
  · change (u⁻¹).1 = L+M*(diagGL d).1
    -- First transport the inverse in the group of units, not in the matrix ring.
    have huinv : u⁻¹ = diagGL (fun i => (m34SatUnit O (d i))⁻¹) := by
      change (diagGL (fun i => m34SatUnit O (d i)))⁻¹ =
        diagGL ((fun i => m34SatUnit O (d i))⁻¹)
      exact (map_inv diagGL _).symm
    simp only [huinv, coe_diagGL]
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases h : (d i).1 ∈ O <;>
        simp [L,M,m34SatUnit,h,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply]
    · simp [L,M,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,hij]

/-- Exact saturation under the two integral Smith factors. The left
factor is not mistakenly included in the new saturating matrix. -/
lemma m34_sat_integral_transport (d u k l : GL n K)
    (hs : Sat O.matrix d u) (hk : k ∈ intGL n O) (hl : l ∈ intGL n O) :
    Sat O.matrix (k*d*l) (l⁻¹*u) := by
  obtain ⟨hu,hdu,L,hL,M,hM,hEq⟩ := hs
  have hki : (k⁻¹).1 ∈ O.matrix := hk.isIntMatrix_inv
  have hl' : l.1 ∈ O.matrix := hl.isIntMatrix
  have hli : (l⁻¹).1 ∈ O.matrix := hl.isIntMatrix_inv
  have hk' : k.1 ∈ O.matrix := hk.isIntMatrix
  refine ⟨?_,?_,L*l.1,O.matrix.mul_mem hL hl',M*(k⁻¹).1,O.matrix.mul_mem hM hki,?_⟩
  · exact O.matrix.mul_mem hli hu
  · have H : (k*d*l)*(l⁻¹*u) = k*(d*u) := by group
    change ((k*d*l)*(l⁻¹*u)).1 ∈ O.matrix
    rw [H, Units.val_mul]
    exact O.matrix.mul_mem hk' hdu
  · change ((l⁻¹*u)⁻¹).1 = L*l.1+(M*(k⁻¹).1)*(k*d*l).1
    have H : (l⁻¹*u)⁻¹ = u⁻¹*l := by group
    rw [H, Units.val_mul, hEq, add_mul]
    simp only [Units.val_mul]
    have he : (k⁻¹).1*k.1=1 := by
      simpa only [Units.val_mul, Units.val_one] using
        congrArg (fun x : GL n K => x.1) (inv_mul_cancel k)
    calc
      L*l.1+M*d.1*l.1 = L*l.1+M*(k⁻¹).1*k.1*d.1*l.1 := by
        rw [Matrix.mul_assoc M (k⁻¹).1 k.1,he,Matrix.mul_one]
      _ = _ := by noncomm_ring

end Sat

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]

/-- Finite idele product from the actual multiplier, before the two
inverse determinant prices are combined. -/
lemma m34_multiplier_sq_product (g : Gf E n) :
    ‖finMultiplier g‖ ^ 2 = (∏ᶠ w : FinPlace E,
      ‖((saturatingElem g.1).1.1.det) w‖)⁻¹ := by
  classical
  let x : (𝔸f E)ˣ := Matrix.GeneralLinearGroup.det (saturatingElem g.1).1
  have hx : 0 < ideleAbs (finIdeleIncl x) := ideleAbs_pos
  have h : ‖finMultiplier g‖ = (Real.sqrt (ideleAbs (finIdeleIncl x)))⁻¹ := by
    change ‖chiFin x‖ = _
    simp [chiFin,chiAdelic,Circle.norm_coe,norm_inv,norm_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have habs : ideleAbs (finIdeleIncl x) =
      ∏ᶠ w : FinPlace E, ‖x.1 w‖ := by
    simp [ideleAbs, finIdeleIncl]
  calc
    ‖finMultiplier g‖ ^ 2 = (Real.sqrt (ideleAbs (finIdeleIncl x)))⁻¹ ^ 2 :=
      congrArg (fun r : ℝ => r ^ 2) h
    _ = (ideleAbs (finIdeleIncl x))⁻¹ := by rw [inv_pow, Real.sq_sqrt hx.le]
    _ = (∏ᶠ w : FinPlace E, ‖x.1 w‖)⁻¹ := congrArg (fun r : ℝ => r⁻¹) habs
    _ = _ := rfl

/-- Transport the local determinant values for a finite set of exceptional
places to one exact global index product. Outside T no negative exponent
is charged. This is a finite-support product, not an Euler product. -/
theorem m34_index_product_of_local_prices (g : Gf E n) (T : Finset (FinPlace E))
    (neg : FinPlace E → ℕ)
    (hzero : ∀ w ∉ T, neg w=0)
    (hval : ∀ w : FinPlace E, v (((saturatingElem g.1).1.1.det) w)=
      WithZero.exp (-(neg w:ℤ))) :
    ‖finMultiplier g‖ ^ 2 = ∏ w ∈ T,(w.q:ℝ)^(neg w) := by
  have hnorm (w : FinPlace E) : ‖((saturatingElem g.1).1.1.det) w‖ =
      ((w.q:ℝ)^neg w)⁻¹ := by
    let x : (𝔸f E)ˣ := Matrix.GeneralLinearGroup.det (saturatingElem g.1).1
    have hne : ((saturatingElem g.1).1.1.det) w ≠ 0 := by
      change (evalAt w) x.1 ≠ 0
      exact (Units.map (evalAt w).toMonoidHom x).ne_zero
    rw [norm_locField_eq_q_zpow hne,hval w]
    simp [_root_.zpow_neg]
  rw [m34_multiplier_sq_product]
  simp_rw [hnorm]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s:=T) (by
    intro w hw
    by_contra hn
    exact hw (by simp [hzero w hn]))]
  simp [Finset.prod_inv_distrib]

end Zeta23Arithmetic.Research.Step4Compression.Continuation
