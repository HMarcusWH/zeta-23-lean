import Zeta23Arithmetic.Research.Step4Compression.S3.IsotypicDefinitions
import Zeta23Arithmetic.Research.Step4Compression.S3.BlockSpectrum

noncomputable section
open Matrix Module Finset
open scoped Matrix ComplexOrder BigOperators
namespace Zeta23Arithmetic.Research.Step4Compression.S3

private def twirl {G : Type} [Fintype G] {d e : ℕ}
    (U : G → Matrix (Fin d) (Fin d) ℂ)
    (V : G → Matrix (Fin e) (Fin e) ℂ)
    (M : Matrix (Fin d) (Fin e) ℂ) :=
  (Fintype.card G:ℝ)⁻¹ • ∑ s : G, U s * M * (V s)ᴴ

/-- Left translation permutes the actual finite group average. -/
private theorem twirl_commutes {G : Type} [Group G] [Fintype G] {d e : ℕ}
    (U : G → Matrix (Fin d) (Fin d) ℂ)
    (V : G → Matrix (Fin e) (Fin e) ℂ)
    (M : Matrix (Fin d) (Fin e) ℂ)
    (hU : ∀ s t, U (s*t)=U s*U t)
    (hV : ∀ s t, V (s*t)=V s*V t)
    (hunit : ∀ s, (V s)ᴴ*V s=1) (g : G) :
    U g * twirl U V M = twirl U V M * V g := by
  classical
  have h : U g * twirl U V M * (V g)ᴴ = twirl U V M := by
    unfold twirl
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    congr 1
    calc
      _ = ∑ s : G, U (g*s)*M*(V (g*s))ᴴ := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [hU,hV,Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = ∑ s : G, U s*M*(V s)ᴴ := by
        exact Equiv.sum_comp (Equiv.mulLeft g) (fun s => U s*M*(V s)ᴴ)
  have he := congrArg (fun A => A * V g) h
  simpa only [Matrix.mul_assoc,hunit g,Matrix.mul_one] using he

/-- Kernel and range invariance prove the off-isotypic Schur assertion.
No scalar commutant formula is supplied as a premise. -/
private theorem intertwiner_zero {G : Type} {d e : ℕ}
    (U : G → Matrix (Fin d) (Fin d) ℂ)
    (V : G → Matrix (Fin e) (Fin e) ℂ)
    (hU : MatrixIrreducible U) (hV : MatrixIrreducible V)
    (hne : MatrixInequivalent U V) (T : Matrix (Fin d) (Fin e) ℂ)
    (h : ∀ g, U g*T=T*V g) : T=0 := by
  classical
  let L := T.mulVecLin
  have hc (g : G) (x : Fin e → ℂ) :
      (U g).mulVecLin (L x) = L ((V g).mulVecLin x) := by
    have hh := congrArg (fun M : Matrix (Fin d) (Fin e) ℂ => M.mulVecLin x) (h g)
    simpa only [Matrix.mulVecLin_mul,LinearMap.comp_apply,L] using hh
  by_contra ht
  have hL : L≠0 := by
    intro hz
    apply ht
    apply Matrix.ext_of_mulVec_single
    intro j
    change L (Pi.single j 1) = (0 : Matrix (Fin d) (Fin e) ℂ) *ᵥ Pi.single j 1
    rw [hz, LinearMap.zero_apply, Matrix.zero_mulVec]
  have hk : LinearMap.ker L = ⊥ := by
    rcases hV (LinearMap.ker L) (by
      intro g x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [←hc g x,hx,map_zero]) with hbot|htop
    · exact hbot
    · exfalso
      apply hL
      apply LinearMap.ext
      intro x
      have hx : x ∈ LinearMap.ker L := by rw [htop]; exact Submodule.mem_top
      exact LinearMap.mem_ker.mp hx
  have hr : LinearMap.range L = ⊤ := by
    rcases hU (LinearMap.range L) (by
      intro g y hy
      obtain ⟨x,rfl⟩ := hy
      exact ⟨(V g).mulVecLin x,(hc g x).symm⟩) with hbot|htop
    · exfalso
      apply hL
      apply LinearMap.ext
      intro x
      have hx : L x ∈ LinearMap.range L := ⟨x,rfl⟩
      rw [hbot,Submodule.mem_bot] at hx
      exact hx
    · exact htop
  let E := LinearEquiv.ofBijective L
    ⟨LinearMap.ker_eq_bot.mp hk,LinearMap.range_eq_top.mp hr⟩
  apply hne
  exact ⟨E,hc⟩

/-- On one nonzero irreducible complex representation an eigenvalue
exists, and its nonzero eigenspace is invariant under the action.
Irreducibility then makes the intertwiner scalar. -/
private theorem intertwiner_scalar {G : Type} {d : ℕ}
    (U : G → Matrix (Fin d) (Fin d) ℂ) (hd : 0<d)
    (hU : MatrixIrreducible U) (T : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ g, U g*T=T*U g) :
    ∃ c : ℂ,T=c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let L : Module.End ℂ (Fin d → ℂ) := T.mulVecLin
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue L
  have hm (g : G) (x : Fin d → ℂ) :
      (U g).mulVecLin (L x)=L ((U g).mulVecLin x) := by
    have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.mulVecLin x) (h g)
    simpa only [Matrix.mulVecLin_mul,LinearMap.comp_apply,L] using hh
  have htop : L.eigenspace c = ⊤ := by
    rcases hU (L.eigenspace c) (by
      intro g x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [←hm g x,hx,map_smul]) with hb|ht
    · exact False.elim ((Module.End.hasEigenvalue_iff.mp hc) hb)
    · exact ht
  refine ⟨c,Matrix.ext_of_mulVec_single (fun j=>?_ )⟩
  have hx : Pi.single j (1:ℂ) ∈ L.eigenspace c := by rw [htop]; trivial
  have he := Module.End.mem_eigenspace_iff.mp hx
  change L (Pi.single j 1) = _
  rw [he,Matrix.smul_mulVec,Matrix.one_mulVec]

private theorem twirl_trace {G : Type} [Group G] [Fintype G] {d : ℕ}
    (U : G → Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ)
    (hunit : ∀ s, (U s)ᴴ*U s=1) :
    Matrix.trace (twirl U U M)=Matrix.trace M := by
  classical
  have hcard : (Fintype.card G:ℝ)≠0 := by positivity
  unfold twirl
  rw [Matrix.trace_smul,Matrix.trace_sum]
  have h (s : G) : Matrix.trace (U s*M*(U s)ᴴ)=Matrix.trace M := by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hunit s,Matrix.one_mul]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card G:ℂ)≠0 := by exact_mod_cast hcard
  change ((Fintype.card G:ℝ)⁻¹:ℝ) • ((Fintype.card G:ℂ)*Matrix.trace M)=_
  rw [Complex.real_smul]
  push_cast
  field_simp

private theorem twirl_scalar {G : Type} [Group G] [Fintype G] {d : ℕ}
    (U : G → Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hd : 0<d) (hm : ∀ s t,U (s*t)=U s*U t)
    (hu : ∀ s,(U s)ᴴ*U s=1) (hi : MatrixIrreducible U) :
    twirl U U M=(Matrix.trace M/(d:ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨c,hc⟩ := intertwiner_scalar U hd hi (twirl U U M)
    (twirl_commutes U U M hm hm hu)
  have ht := twirl_trace U M hu
  rw [hc,Matrix.trace_smul,Matrix.trace_one] at ht
  have hd0 : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have he : c=Matrix.trace M/(d:ℂ) := by
    apply (eq_div_iff hd0).2
    simpa [smul_eq_mul] using ht
  rw [hc,he]

/-- S3.06: finite group average is the partial trace on each diagonal
irreducible block divided by its dimension, with all off-block slices
zero. Actual slice covariance is exposed rather than manufactured. -/
theorem orbit_average_block_formula
    (G : Type) [Group G] [Fintype G]
    (D r : ℕ) (d m : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (d b) × Fin (m b)) ≃ Fin D)
    (U : ∀ b : Fin r, G → Matrix (Fin (d b)) (Fin (d b)) ℂ)
    (P : G → Matrix (Fin D) (Fin D) ℂ)
    (hd : ∀ b, 0<d b) (hm : ∀ b s t,U b (s*t)=U b s*U b t)
    (hu : ∀ b s,(U b s)ᴴ*U b s=1 ∧ U b s*(U b s)ᴴ=1)
    (hi : ∀ b,MatrixIrreducible (U b))
    (hne : ∀ b c,b≠c → MatrixInequivalent (U b) (U c))
    (hcov : ∀ b c i k s,isotypicSlice e (P s) b c i k =
      U b s*isotypicSlice e (P 1) b c i k*(U c s)ᴴ) :
    (∀ b i k,isotypicSlice e (averageProjection P) b b i k =
      (Matrix.trace (isotypicSlice e (P 1) b b i k)/(d b:ℂ)) •
        (1 : Matrix (Fin (d b)) (Fin (d b)) ℂ)) ∧
    (∀ b c,b≠c → ∀ i k,isotypicSlice e (averageProjection P) b c i k=0) := by
  classical
  have he (b c : Fin r) (i : Fin (m b)) (k : Fin (m c)) :
      isotypicSlice e (averageProjection P) b c i k =
        twirl (U b) (U c) (isotypicSlice e (P 1) b c i k) := by
    have hs : (Fintype.card G:ℝ)⁻¹ • (∑ s : G,isotypicSlice e (P s) b c i k) =
        twirl (U b) (U c) (isotypicSlice e (P 1) b c i k) := by
      unfold twirl
      congr 1
      exact Finset.sum_congr rfl (fun s _ => hcov b c i k s)
    rw [←hs]
    ext v w
    simp [isotypicSlice,averageProjection,Matrix.sum_apply,Matrix.smul_apply]
  constructor
  · intro b i k
    rw [he]
    exact twirl_scalar (U b) _ (hd b) (hm b) (fun s=>(hu b s).1) (hi b)
  · intro b c hbc i k
    rw [he]
    exact intertwiner_zero (U b) (U c) (hi b) (hi c) (hne b c hbc) _
      (twirl_commutes (U b) (U c) _ (hm b) (hm c) (fun s=>(hu c s).1))

/-- S3.07: after diagonalizing the Hermitian multiplicity blocks in an
actual orthonormal basis, the full repeated-coordinate tail is exactly
the weighted multiplicity tail, not the count of distinct eigenvalues. -/
theorem coverage_of_block_tail_count
    (D r : ℕ) (d m : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (d b) × Fin (m b)) ≃ Fin D)
    (A : Matrix (Fin D) (Fin D) ℂ) («λs» : ∀ b,Fin (m b) → ℝ)
    (μ B : ℝ) (hd : ∀ b,0<d b) (hμ : 0 ≤ μ)
    («hλ» : ∀ b i,0 ≤ «λs» b i)
    (hA : ∀ a b : (Σ c : Fin r,Fin (d c) × Fin (m c)),
      A (e a) (e b)=if a=b then ((«λs» a.1 a.2.2/(d a.1:ℝ):ℝ):ℂ) else 0)
    (hbound : (∑ b,(d b:ℝ)*(Finset.univ.filter
      (fun i : Fin (m b)=>«λs» b i<(d b:ℝ)*μ)).card) ≤ 2*(D:ℝ)/B^2) :
    ∃ (H : Submodule ℂ (Fin D → ℂ)) (S : Matrix (Fin D) (Fin D) ℂ),
      IsRangeProjection S H ∧ (A-μ • S).PosSemidef ∧
      (1-2/B^2)*(D:ℝ) ≤ finrank ℂ H := by
  classical
  let v (i : Fin D) : ℝ :=
    «λs» (e.symm i).1 (e.symm i).2.2/(d (e.symm i).1:ℝ)
  have hv : ∀ i,0 ≤ v i := fun i=>div_nonneg («hλ» _ _) (by positivity)
  have hdiag : A=Matrix.diagonal (fun i=>(v i:ℂ)) := by
    ext i j
    have he := hA (e.symm i) (e.symm j)
    simpa [v,Matrix.diagonal_apply,e.symm.injective.eq_iff] using he
  let bad (b : Fin r) (i : Fin (m b)) : Prop := «λs» b i<(d b:ℝ)*μ
  have hbad (a : (Σ b : Fin r,Fin (d b) × Fin (m b))) :
      v (e a) < μ ↔ bad a.1 a.2.2 := by
    have hv_e : v (e a) = «λs» a.1 a.2.2/(d a.1:ℝ) :=
      congrArg (fun z : (Σ b : Fin r,Fin (d b) × Fin (m b)) =>
        «λs» z.1 z.2.2/(d z.1:ℝ)) (e.symm_apply_apply a)
    rw [hv_e]
    unfold bad
    rw [div_lt_iff₀ (by exact_mod_cast hd a.1),mul_comm]
  let toSource : {a : (Σ b : Fin r,Fin (d b) × Fin (m b)) // bad a.1 a.2.2} ≃
      {i : Fin D // v i<μ} := Equiv.subtypeEquiv e fun a => (hbad a).symm
  let splitBad : {a : (Σ b : Fin r,Fin (d b) × Fin (m b)) // bad a.1 a.2.2} ≃
      (Σ b : Fin r,Fin (d b) × {i : Fin (m b) // bad b i}) :=
    { toFun := fun a => ⟨a.1.1,(a.1.2.1,⟨a.1.2.2,a.2⟩)⟩
      invFun := fun a => ⟨⟨a.1,(a.2.1,a.2.2.1)⟩,a.2.2.2⟩
      left_inv := by
        rintro ⟨⟨b,w,i⟩,hi⟩
        rfl
      right_inv := by
        rintro ⟨b,w,i,hi⟩
        rfl }
  let E := toSource.symm.trans splitBad
  have hc := Fintype.card_congr E
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype] at hc
  change (Finset.univ.filter (fun i : Fin D=>v i<μ)).card =
    ∑ b,d b*(Finset.univ.filter (bad b)).card at hc
  have hcount : ((Finset.univ.filter (fun i : Fin D=>v i<μ)).card:ℝ) =
      ∑ b,(d b:ℝ)*(Finset.univ.filter (bad b)).card := by exact_mod_cast hc
  apply coverage_of_diagonal_tail_count D A v μ B hμ hv hdiag
  rw [hcount]
  exact hbound

end Zeta23Arithmetic.Research.Step4Compression.S3
