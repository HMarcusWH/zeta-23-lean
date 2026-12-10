import Zeta23.Step4Compression.Weighted.S2.LogTailBound
import Zeta23Arithmetic.Research.Step4Compression.Continuation.CharacterZeroBandCount
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
An explicit tail for the actual signed residues on Re(s)=7/8.

The Jensen discs count the boundary itself, without doubling a reflected
half-strip.  Both signs of the ordinate and every integer-band endpoint are
retained.  Primitive reduction is used only through the existing equality of
analytic orders; the conductor-one case uses the explicit zeta growth bound.
No SevenEighthsNonvanishing, twist avoidance, selected-prime upper, or unknown
zero-count constant occurs in the tail statement.

The Jensen argument below adapts the explicitly attributed local-count proof
in Zeta23.ThmE.LocalCountChi (Anthropic, PBC; Apache-2.0).  The actual residue,
entire-character and quadratic-twist definitions retain the Alpoge / Claude /
Anthropic port provenance lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207.
-/

noncomputable section
open Complex Real Filter Set DirichletCharacter
open scoped BigOperators Topology
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Analytic.Perron
open Zeta23Arithmetic.Research.Step4Compression.Continuation

namespace Zeta23.Step4Compression.Weighted.S2

private abbrev TailStrip := {z : ℂ // 0 < z.re ∧ z.re < 1}

private theorem boundary_distance {z : ℂ} {t : ℝ}
    (hre : z.re = (7 : ℝ)/8) (him : |z.im-t| ≤ 1/2) :
    ‖z - (2 + (t : ℂ)*I)‖ ≤ (247 : ℝ)/200 := by
  have hr : (z - (2 + (t : ℂ)*I)).re = -(9 : ℝ)/8 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.re_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hre]
    ring
  have hi : (z - (2 + (t : ℂ)*I)).im = z.im-t := by simp
  have hsq : ‖z - (2 + (t : ℂ)*I)‖ ^ 2 ≤ ((247 : ℝ)/200)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
    have h := abs_le.mp him
    have hp : 0 ≤ (1/2-(z.im-t))*(1/2+(z.im-t)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hp]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq

private theorem boundary_rescale_order {f : ℂ → ℂ} {c κ u w : ℂ}
    (hf : AnalyticAt ℂ f (c+κ*w)) (hκ : κ ≠ 0) (hu : u ≠ 0) :
    analyticOrderNatAt (fun z => f (c+κ*z)*u) w =
      analyticOrderNatAt f (c+κ*w) := by
  unfold analyticOrderNatAt
  congr 1
  have ha : AnalyticAt ℂ (fun z : ℂ => c+κ*z) w := by fun_prop
  have hc : AnalyticAt ℂ (fun z : ℂ => f (c+κ*z)) w := hf.comp_of_eq ha rfl
  have he : (fun z : ℂ => f (c+κ*z)*u) =
      (fun z : ℂ => f (c+κ*z)) * (fun _ : ℂ => u) := rfl
  rw [he, analyticOrderAt_mul hc analyticAt_const,
    (analyticAt_const).analyticOrderAt_eq_zero.mpr hu, add_zero]
  have hd : deriv (fun z : ℂ => c+κ*z) w ≠ 0 := by
    rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'']
    simpa using hκ
  simpa [Function.comp_def] using
    (analyticOrderAt_comp_of_deriv_ne_zero (f := f) ha hd)

/-- A closed boundary window of height one, counted with multiplicity.
The geometric ratio is 0.95/0.65=19/13. -/
private theorem boundary_window_jensen (f : ℂ → ℂ) (t Q : ℝ)
    (hQ : 1 ≤ Q)
    (ha : ∀ z : ℂ, ‖z-(2+(t:ℂ)*I)‖ ≤ 2 → AnalyticAt ℂ f z)
    (hc : 1/3 ≤ ‖f (2+(t:ℂ)*I)‖)
    (hb : ∀ z : ℂ, ‖z-(2+(t:ℂ)*I)‖ ≤ (361:ℝ)/200 →
      ‖f z‖ ≤ 8*Q*(|t|+5))
    (S : Finset ℂ)
    (hs : ∀ z ∈ S, z.re = (7:ℝ)/8 ∧ |z.im-t| ≤ 1/2 ∧ f z = 0) :
    ((∑ z ∈ S, analyticOrderNatAt f z : ℕ) : ℝ) ≤
      Real.log (24*Q*(|t|+5)) / Real.log ((19:ℝ)/13) := by
  classical
  have hQ0 : 0 < Q := by linarith
  let c : ℂ := 2+(t:ℂ)*I
  let κ : ℂ := (19:ℂ)/10
  have hκ : κ ≠ 0 := by norm_num [κ]
  have hnκ : ‖κ‖ = (19:ℝ)/10 := by norm_num [κ]
  have hnc : 0 < ‖f c‖ := by dsimp [c]; linarith
  have hc0 : f c ≠ 0 := norm_pos_iff.mp hnc
  let u := (f c)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hc0
  have hnu : ‖u‖ ≤ 3 := by
    rw [show ‖u‖ = ‖f c‖⁻¹ by simp [u]]
    rw [inv_le_comm₀ hnc (by norm_num)]
    dsimp [c]
    linarith
  let G : ℂ → ℂ := fun z => f (c+κ*z)*u
  have hG0 : G 0 = 1 := by simp [G, u, hc0]
  have hGan {z : ℂ} (hz : ‖z‖ ≤ (21:ℝ)/20) : AnalyticAt ℂ G z := by
    have hf : AnalyticAt ℂ f (c+κ*z) := ha _ (by
      change ‖c+κ*z-c‖ ≤ 2
      rw [add_sub_cancel_left, norm_mul, hnκ]
      nlinarith)
    have hcomp := hf.comp_of_eq
      (show AnalyticAt ℂ (fun z : ℂ => c+κ*z) z by fun_prop) rfl
    exact hcomp.mul analyticAt_const
  have hfin : (SetOfZeros 1 G).Finite := by
    have h := Zeta23.RvM.finite_zeros_closedBall (f := G)
      (R := 1.05) (r := 1) (by norm_num)
      (fun z hz => hGan (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
      (z₀ := 0) (by simp; norm_num)
      (by rw [hG0]; exact one_ne_zero)
    exact h.subset (by intro z hz; exact hz)
  have hGa : AnalyticOnNhd ℂ G (Metric.closedBall 0 1) := by
    intro z hz
    apply hGan
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  have hGb : ∀ z : ℂ, ‖z‖ ≤ (0.95:ℝ) → ‖G z‖ ≤ 24*Q*(|t|+5) := by
    intro z hz
    have hb' := hb (c+κ*z) (by
      change ‖c+κ*z-c‖ ≤ (361:ℝ)/200
      rw [add_sub_cancel_left, norm_mul, hnκ]
      nlinarith)
    calc ‖G z‖ = ‖f (c+κ*z)‖ * ‖u‖ := norm_mul _ _
      _ ≤ (8*Q*(|t|+5))*3 := mul_le_mul hb' hnu (norm_nonneg _)
        (by positivity)
      _ = _ := by ring
  have hZ := ZerosBound (B := 24*Q*(|t|+5)) (r := (0.65:ℝ))
    (R := (0.95:ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hGa hG0 hfin hGb
  let Z : Finset ℂ := (finiteSetOfZeros_mono (by norm_num : (0.65:ℝ)<1) hfin).toFinset
  let φ : ℂ → ℂ := fun z => (z-c)/κ
  have hφinv (z : ℂ) : c+κ*φ z=z := by dsimp [φ]; field_simp; ring
  have hφinj : Function.Injective φ := by
    intro a b h
    have := congrArg (fun z => c+κ*z) h
    simpa only [hφinv] using this
  have hφmem {z : ℂ} (hz : z ∈ S) : φ z ∈ Z := by
    apply Set.Finite.mem_toFinset.mpr
    constructor
    · change ‖(z-c)/κ‖ ≤ (0.65:ℝ)
      rw [norm_div, hnκ, div_le_iff₀ (by norm_num)]
      have h := boundary_distance (hs z hz).1 (hs z hz).2.1
      change ‖z-c‖ ≤ (247:ℝ)/200 at h
      linarith
    · change f (c+κ*φ z)*u=0
      rw [hφinv, (hs z hz).2.2, zero_mul]
  have horder {z : ℂ} (hz : z ∈ S) :
      analyticOrderNatAt G (φ z) = analyticOrderNatAt f z := by
    have hf : AnalyticAt ℂ f (c+κ*φ z) := by
      rw [hφinv]
      apply ha
      have h := boundary_distance (hs z hz).1 (hs z hz).2.1
      linarith
    simpa only [G, hφinv] using boundary_rescale_order hf hκ hu
  have hcount : ∑ z ∈ S, analyticOrderNatAt f z ≤
      ∑ w ∈ Z, analyticOrderNatAt G w := by
    calc _ = ∑ z ∈ S, analyticOrderNatAt G (φ z) :=
      Finset.sum_congr rfl fun z hz => (horder hz).symm
      _ = ∑ w ∈ S.image φ, analyticOrderNatAt G w :=
        (Finset.sum_image fun a _ b _ h => hφinj h).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (by
        intro w hw
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
        exact hφmem hz)
  calc _ ≤ ((∑ w ∈ Z, analyticOrderNatAt G w : ℕ) : ℝ) := by exact_mod_cast hcount
    _ ≤ 1/Real.log ((0.95:ℝ)/0.65) * Real.log (24*Q*(|t|+5)) := by
      exact_mod_cast hZ
    _ = _ := by norm_num; ring

/-- A primitive reduction supplies an explicit level-sensitive count for
the actual entire-character orders, including the principal correction. -/
private theorem entireL_boundary_window {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : 4 ≤ |t|)
    (S : Finset ℂ)
    (hs : ∀ z ∈ S, z.re=(7:ℝ)/8 ∧ |z.im-t|≤1/2) :
    ((∑ z ∈ S, analyticOrderNatAt (entireL χ) z : ℕ) : ℝ) ≤
      Real.log (24*(q:ℝ)*(|t|+5)) / Real.log ((19:ℝ)/13) := by
  classical
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hcond : (χ.conductor:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  let c : ℂ := 2+(t:ℂ)*I
  have hneq {z : ℂ} (hz : ‖z-c‖ ≤ 2) : z ≠ 1 := by
    intro e
    have hi := Complex.abs_im_le_norm (z-c)
    rw [e] at hi
    have : |t| ≤ 2 := by simpa [c] using hi.trans hz
    linarith
  have han (z : ℂ) (hz : ‖z-c‖≤2) : AnalyticAt ℂ ψ.LFunction z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [eventually_ne_nhds (hneq hz)] with w hw
    exact differentiableAt_LFunction ψ w (.inl hw)
  have hg (z : ℂ) (hz : ‖z-c‖≤(361:ℝ)/200) :
      ‖ψ.LFunction z‖ ≤ 8*(q:ℝ)*(|t|+5) := by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z-c)).trans hz)).1
    have hre' : (0.15:ℝ) ≤ z.re := by simp [c] at hre; linarith
    have him : |z.im|+3 ≤ |t|+5 := by
      have h := abs_add_le (z.im-t) t
      have hi := (Complex.abs_im_le_norm (z-c)).trans hz
      have hi' : |z.im-t| ≤ (361:ℝ)/200 := by simpa [c] using hi
      have he : z.im-t+t=z.im := by ring
      rw [he] at h
      linarith
    by_cases h1 : χ.conductor=1
    · have hone {r : ℕ} [NeZero r] (hr : r=1)
          (ξ : DirichletCharacter ℂ r) : ξ.LFunction z=riemannZeta z := by
        subst r
        simp only [DirichletCharacter.LFunction_modOne_eq]
      have hζ : ψ.LFunction z=riemannZeta z := hone h1 ψ
      have hd : 1 ≤ ‖z-1‖ := by
        have h := abs_add_le (t-z.im) z.im
        have hi := (Complex.abs_im_le_norm (z-c)).trans hz
        have hi' : |t-z.im| ≤ (361:ℝ)/200 := by
          simpa [c, abs_sub_comm] using hi
        have he : t-z.im+z.im=t := by ring
        rw [he] at h
        have him' := Complex.abs_im_le_norm (z-1)
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at him'
        linarith
      rw [hζ]
      have h := Zeta23.RvM.zeta_growth_right_at z hre' hd
      rw [Real.rpow_one] at h
      nlinarith [abs_nonneg z.im, abs_nonneg t]
    · have hprim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
      have hq1 : 1 < χ.conductor := by have := NeZero.pos χ.conductor; omega
      have hn : ψ ≠ 1 := ne_one_of_primitive hq1 hprim
      have h := Zeta23.ThmE.LFunction_growth_right_uniform hn hre'
      exact h.trans (by gcongr)
  let S' := S.filter fun z => analyticOrderNatAt (entireL χ) z ≠ 0
  have ho {z : ℂ} (hz : z ∈ S) :
      analyticOrderNatAt (entireL χ) z = analyticOrderNatAt ψ.LFunction z := by
    have hz1 : z ≠ 1 := by intro e; have h := (hs z hz).1; simp [e] at h
    exact order_entireL_eq_primitive χ (by rw [(hs z hz).1]; norm_num) hz1
  have hzero {z : ℂ} (hz : z ∈ S') : ψ.LFunction z = 0 := by
    obtain ⟨hz,hne⟩ := Finset.mem_filter.mp hz
    by_contra hn
    have hz' := boundary_distance (hs z hz).1 (hs z hz).2
    have haz : AnalyticAt ℂ ψ.LFunction z := han z (by dsimp [c] at *; linarith)
    exact hne ((ho hz).trans (by
      simp [analyticOrderNatAt, haz.analyticOrderAt_eq_zero.mpr hn]))
  have hh := boundary_window_jensen ψ.LFunction t (q:ℝ) hq han
    (Zeta23.ThmE.LFunction_lower_bound_two (by simp)) hg S'
    (fun z hz => ⟨(hs z (Finset.mem_filter.mp hz).1).1,
      (hs z (Finset.mem_filter.mp hz).1).2,hzero hz⟩)
  have he : ∑ z ∈ S, analyticOrderNatAt (entireL χ) z =
      ∑ z ∈ S', analyticOrderNatAt ψ.LFunction z := by
    rw [show ∑ z ∈ S, analyticOrderNatAt (entireL χ) z =
        ∑ z ∈ S', analyticOrderNatAt (entireL χ) z from
      (Finset.sum_filter_ne_zero _).symm]
    exact Finset.sum_congr rfl fun z hz => ho (Finset.mem_filter.mp hz).1
  rwa [he]

private theorem entireL_boundary_band {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 5 ≤ n)
    (S : Finset ℂ)
    (hs : ∀ z ∈ S, z.re=(7:ℝ)/8 ∧ ⌊|z.im|⌋₊=n) :
    ((∑ z ∈ S, analyticOrderNatAt (entireL χ) z : ℕ) : ℝ) ≤
      2 * Real.log (24*(q:ℝ)*((n:ℝ)+6)) / Real.log ((19:ℝ)/13) := by
  classical
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hL : 0 < Real.log ((19:ℝ)/13) := Real.log_pos (by norm_num)
  have hq : (0:ℝ) < (q:ℝ) := by exact_mod_cast NeZero.pos q
  let S₊ := S.filter fun z => 0 ≤ z.im
  let S₋ := S.filter fun z => ¬ 0 ≤ z.im
  have hb {z : ℂ} (hz : z ∈ S) : (n:ℝ) ≤ |z.im| ∧ |z.im| < (n:ℝ)+1 := by
    have h₁ := Nat.floor_le (abs_nonneg z.im)
    have h₂ := Nat.lt_floor_add_one |z.im|
    rw [(hs z hz).2] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have hp := entireL_boundary_window χ ((n:ℝ)+1/2)
    (by rw [abs_of_pos (by linarith)]; linarith) S₊ (by
      intro z hz
      obtain ⟨hz,hzi⟩ := Finset.mem_filter.mp hz
      have hz' := hb hz
      rw [abs_of_nonneg hzi] at hz'
      exact ⟨(hs z hz).1, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
  have hm := entireL_boundary_window χ (-((n:ℝ)+1/2))
    (by rw [abs_neg,abs_of_pos (by linarith)]; linarith) S₋ (by
      intro z hz
      obtain ⟨hz,hzi⟩ := Finset.mem_filter.mp hz
      have hz' := hb hz
      rw [abs_of_neg (lt_of_not_ge hzi)] at hz'
      exact ⟨(hs z hz).1, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
  have hlog : Real.log (24*(q:ℝ)*(((n:ℝ)+1/2)+5)) ≤
      Real.log (24*(q:ℝ)*((n:ℝ)+6)) := by
    apply Real.log_le_log (by positivity)
    nlinarith
  rw [abs_of_pos (by linarith : 0 < (n:ℝ)+1/2)] at hp
  rw [abs_neg,abs_of_pos (by linarith : 0 < (n:ℝ)+1/2)] at hm
  have hh : ∑ z ∈ S, analyticOrderNatAt (entireL χ) z =
      (∑ z ∈ S₊, analyticOrderNatAt (entireL χ) z) +
      ∑ z ∈ S₋, analyticOrderNatAt (entireL χ) z := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun z => 0 ≤ z.im) _).symm
  rw [hh, Nat.cast_add]
  have h₁ := hp.trans (div_le_div_of_nonneg_right hlog hL.le)
  have h₂ := hm.trans (div_le_div_of_nonneg_right hlog hL.le)
  linarith

private theorem boundary_denominator_lower {z : ℂ} {n : ℕ}
    (hn : 5 ≤ n) (hz : ⌊|z.im|⌋₊=n) :
    (n:ℝ)^2 ≤ ‖z*(1-z)‖ := by
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hb := Nat.floor_le (abs_nonneg z.im)
  rw [hz] at hb
  have h₁ := hb.trans (Complex.abs_im_le_norm z)
  have h₂ : (n:ℝ) ≤ ‖1-z‖ := hb.trans (by
    simpa using Complex.abs_im_le_norm (1-z))
  rw [pow_two,norm_mul]
  exact mul_le_mul h₁ h₂ hn0 (norm_nonneg _)

private theorem entireL_boundary_finite_band {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 5 ≤ n)
    (S : Finset TailStrip)
    (hs : ∀ z ∈ S, z.1.re=(7:ℝ)/8 ∧ ⌊|z.1.im|⌋₊=n) :
    ∑ z ∈ S, (analyticOrderNatAt (entireL χ) z.1 : ℝ)/‖z.1*(1-z.1)‖ ≤
      (2/Real.log ((19:ℝ)/13)) *
        (Real.log (24*(q:ℝ)*((n:ℝ)+6))/(n:ℝ)^2) := by
  classical
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcount := entireL_boundary_band χ n hn (S.image Subtype.val) (by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact hs w hw)
  have he : ∑ z ∈ S.image Subtype.val, analyticOrderNatAt (entireL χ) z =
      ∑ z ∈ S, analyticOrderNatAt (entireL χ) z.1 :=
    Finset.sum_image fun a _ b _ h => Subtype.ext h
  rw [he] at hcount
  calc _ ≤ ∑ z ∈ S, (analyticOrderNatAt (entireL χ) z.1 : ℝ)/(n:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro z hz
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (sq_pos_of_pos hn0) (boundary_denominator_lower hn (hs z hz).2)
    _ = ((∑ z ∈ S, analyticOrderNatAt (entireL χ) z.1 : ℕ):ℝ)/(n:ℝ)^2 := by
      rw [← Finset.sum_div]
      simp only [Nat.cast_sum]
    _ ≤ (2*Real.log (24*(q:ℝ)*((n:ℝ)+6))/Real.log ((19:ℝ)/13))/(n:ℝ)^2 :=
      div_le_div_of_nonneg_right hcount (sq_nonneg _)
    _ = _ := by ring

private theorem entireL_boundary_finite_tail {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 5 ≤ N)
    (S : Finset TailStrip) :
    ∑ z ∈ S, (if z.1.re=(7:ℝ)/8 ∧ (N:ℝ)≤|z.1.im| then
      (analyticOrderNatAt (entireL χ) z.1 : ℝ)/‖z.1*(1-z.1)‖ else 0) ≤
      2/(Real.log ((19:ℝ)/13)*((N:ℝ)-1)) *
        (Real.log (24*(q:ℝ)*((N:ℝ)+5))+1) := by
  classical
  have hL : 0 < Real.log ((19:ℝ)/13) := Real.log_pos (by norm_num)
  have hq : (1:ℝ)≤(q:ℝ) := by exact_mod_cast NeZero.pos q
  let F := S.filter fun z => z.1.re=(7:ℝ)/8 ∧ (N:ℝ)≤|z.1.im|
  let band : TailStrip → ℕ := fun z => ⌊|z.1.im|⌋₊
  let M := F.sup band
  let f : TailStrip → ℝ := fun z =>
    (analyticOrderNatAt (entireL χ) z.1 : ℝ)/‖z.1*(1-z.1)‖
  have hmap : ∀ z ∈ F, band z ∈ Finset.Ico N (M+1) := by
    intro z hz
    refine Finset.mem_Ico.mpr ⟨?_,?_⟩
    · exact (Nat.le_floor_iff (abs_nonneg z.1.im)).mpr (Finset.mem_filter.mp hz).2.2
    · exact Nat.lt_succ_of_le (Finset.le_sup hz)
  have hgroup : ∑ z ∈ F, f z =
      ∑ n ∈ Finset.Ico N (M+1), ∑ z ∈ F.filter (fun z => band z=n), f z :=
    (Finset.sum_fiberwise_of_maps_to hmap f).symm
  have hband (n : ℕ) (hn : n ∈ Finset.Ico N (M+1)) :
      ∑ z ∈ F.filter (fun z => band z=n), f z ≤
        (2/Real.log ((19:ℝ)/13)) *
          (Real.log (24*(q:ℝ)*((n:ℝ)+6))/(n:ℝ)^2) := by
    have hn' : 5 ≤ n := hN.trans (Finset.mem_Ico.mp hn).1
    apply entireL_boundary_finite_band χ n hn'
    intro z hz
    obtain ⟨hz,hb⟩ := Finset.mem_filter.mp hz
    exact ⟨(Finset.mem_filter.mp hz).2.1,hb⟩
  have hA : 1 ≤ 24*(q:ℝ) := by linarith
  calc _ = ∑ z ∈ F, f z := by simp only [F,f,Finset.sum_filter]
    _ = _ := hgroup
    _ ≤ ∑ n ∈ Finset.Ico N (M+1), (2/Real.log ((19:ℝ)/13)) *
        (Real.log (24*(q:ℝ)*((n:ℝ)+6))/(n:ℝ)^2) :=
      Finset.sum_le_sum hband
    _ = (2/Real.log ((19:ℝ)/13)) *
        ∑ n ∈ Finset.Ico N (M+1),
          Real.log (24*(q:ℝ)*((n:ℝ)+6))/(n:ℝ)^2 :=
      (Finset.mul_sum ..).symm
    _ = (2/Real.log ((19:ℝ)/13)) *
        ∑ i ∈ Finset.range (M+1-N),
          Real.log (24*(q:ℝ)*(((N+i:ℕ):ℝ)+6))/((N+i:ℕ):ℝ)^2 := by
      rw [Finset.sum_Ico_eq_sum_range]
    _ ≤ (2/Real.log ((19:ℝ)/13)) *
        ((Real.log (24*(q:ℝ)*((N:ℝ)+5))+1)/((N:ℝ)-1)) :=
      mul_le_mul_of_nonneg_left (log_tail_partial hA N (M+1-N) hN) (by positivity)
    _ = _ := by ring

/-- Explicit boundary tail for every actual entire character.  The integer
cutoff is chosen after the character and the level are fixed. -/
theorem entireL_boundary_tail_le_explicit (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 5 ≤ N) :
    (∑' ρ : {z : ℂ // 0 < z.re ∧ z.re < 1},
      if ρ.1.re = (7 : ℝ)/8 ∧ (N : ℝ) ≤ |ρ.1.im| then
        (analyticOrderNatAt (entireL χ) ρ.1 : ℝ)/‖ρ.1*(1-ρ.1)‖ else 0) ≤
      2/(Real.log ((19:ℝ)/13)*((N:ℝ)-1)) *
        (Real.log (24*(q:ℝ)*((N:ℝ)+5))+1) := by
  classical
  apply Real.tsum_le_of_sum_le
  · intro ρ
    split_ifs <;> positivity
  · exact entireL_boundary_finite_tail χ N hN

private theorem signed_residue_norm_le_order_mass (d : Nat.Primes) (z : ℂ) :
    ‖weightedResidue d z‖ ≤
      (∑ χ : DirichletCharacter ℂ 18480,
        ((analyticOrderNatAt (entireL χ) z : ℝ)/‖z*(1-z)‖ +
          (analyticOrderNatAt (entireL (quadTwist χ (d:ℕ))) z : ℝ)/‖z*(1-z)‖)) /
        (Nat.totient 18480 : ℝ) := by
  classical
  have hsum : ‖∑ χ : DirichletCharacter ℂ 18480,
      ((analyticOrderNatAt (entireL χ) z : ℂ) -
        (analyticOrderNatAt (entireL (quadTwist χ (d:ℕ))) z : ℂ))‖ ≤
      ∑ χ : DirichletCharacter ℂ 18480,
        ((analyticOrderNatAt (entireL χ) z : ℝ) +
          (analyticOrderNatAt (entireL (quadTwist χ (d:ℕ))) z : ℝ)) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro χ _
    simpa only [Complex.norm_natCast] using
      (norm_sub_le (analyticOrderNatAt (entireL χ) z : ℂ)
        (analyticOrderNatAt (entireL (quadTwist χ (d:ℕ))) z : ℂ))
  unfold weightedResidue
  rw [norm_div,norm_div,Complex.norm_natCast]
  calc _ ≤ (∑ χ : DirichletCharacter ℂ 18480,
      ((analyticOrderNatAt (entireL χ) z : ℝ) +
        (analyticOrderNatAt (entireL (quadTwist χ (d:ℕ))) z : ℝ))) /
        (Nat.totient 18480 : ℝ) / ‖z*(1-z)‖ :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)) (norm_nonneg _)
    _ = _ := by
      rw [div_right_comm]
      simp only [Finset.sum_div,add_div]

/-- An unconditional explicit tail for the SAME prime's grouped signed
boundary residues. The triangle inequality is applied only after the actual
signed numerator has been retained; cancellation can only improve this bound. -/
theorem signed_boundary_tail_le_explicit (d : Nat.Primes) (N : ℕ) (hN : 5 ≤ N) :
    (∑' ρ : {z : ℂ // 0 < z.re ∧ z.re < 1},
      if ρ.1.re = (7 : ℝ)/8 ∧ (N : ℝ) ≤ |ρ.1.im|
        then ‖weightedResidue d ρ.1‖ else 0) ≤
      2/(Real.log ((19:ℝ)/13)*((N:ℝ)-1)) *
        (2*Real.log (24*18480*((N:ℝ)+5)) + Real.log (d:ℝ) + 2) := by
  classical
  have hd : 0 < (d:ℝ) := by exact_mod_cast d.2.pos
  letI : NeZero (18480*(d:ℕ)) := ⟨Nat.mul_ne_zero (by norm_num) d.2.ne_zero⟩
  let φ : ℝ := Nat.totient 18480
  have hφ : 0 < φ := by
    exact_mod_cast (Nat.totient_pos.mpr (by norm_num : 0<18480))
  let C := 2/(Real.log ((19:ℝ)/13)*((N:ℝ)-1))
  let U := C*(Real.log (24*18480*((N:ℝ)+5))+1)
  let V := C*(Real.log (24*(18480*(d:ℕ):ℕ)*((N:ℝ)+5))+1)
  let a (χ : DirichletCharacter ℂ 18480) (ρ : TailStrip) : ℝ :=
    if ρ.1.re=(7:ℝ)/8 ∧ (N:ℝ)≤|ρ.1.im| then
      (analyticOrderNatAt (entireL χ) ρ.1 : ℝ)/‖ρ.1*(1-ρ.1)‖ else 0
  let b (χ : DirichletCharacter ℂ 18480) (ρ : TailStrip) : ℝ :=
    if ρ.1.re=(7:ℝ)/8 ∧ (N:ℝ)≤|ρ.1.im| then
      (analyticOrderNatAt (entireL (quadTwist χ (d:ℕ))) ρ.1 : ℝ)/‖ρ.1*(1-ρ.1)‖ else 0
  have hpoint (ρ : TailStrip) :
      (if ρ.1.re=(7:ℝ)/8 ∧ (N:ℝ)≤|ρ.1.im| then ‖weightedResidue d ρ.1‖ else 0) ≤
        (∑ χ : DirichletCharacter ℂ 18480, (a χ ρ+b χ ρ))/φ := by
    by_cases h : ρ.1.re=(7:ℝ)/8 ∧ (N:ℝ)≤|ρ.1.im|
    · simpa only [a,b,φ,if_pos h] using signed_residue_norm_le_order_mass d ρ.1
    · simp [a,b,h]
  have hcard : Fintype.card (DirichletCharacter ℂ 18480)=Nat.totient 18480 := by
    rw [Fintype.card_eq_nat_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hUV : U+V = C*(2*Real.log (24*18480*((N:ℝ)+5))+Real.log (d:ℝ)+2) := by
    have hbase : 0 < (24:ℝ)*18480*((N:ℝ)+5) := by positivity
    have he : (24:ℝ)*(18480*(d:ℕ):ℕ)*((N:ℝ)+5)=
        (24*18480*((N:ℝ)+5))*(d:ℝ) := by push_cast; ring
    dsimp [U,V]
    rw [he,Real.log_mul hbase.ne' hd.ne']
    ring
  apply Real.tsum_le_of_sum_le
  · intro ρ
    split_ifs <;> positivity
  · intro S
    calc _ ≤ ∑ ρ ∈ S, (∑ χ : DirichletCharacter ℂ 18480, (a χ ρ+b χ ρ))/φ :=
        Finset.sum_le_sum fun ρ _ => hpoint ρ
      _ = (∑ χ : DirichletCharacter ℂ 18480,
          ((∑ ρ ∈ S, a χ ρ)+(∑ ρ ∈ S,b χ ρ)))/φ := by
        rw [← Finset.sum_div,Finset.sum_comm]
        simp only [Finset.sum_add_distrib]
      _ ≤ (∑ _χ : DirichletCharacter ℂ 18480, (U+V))/φ := by
        apply div_le_div_of_nonneg_right _ hφ.le
        apply Finset.sum_le_sum
        intro χ _
        exact add_le_add (entireL_boundary_finite_tail χ N hN S)
          (entireL_boundary_finite_tail (quadTwist χ (d:ℕ)) N hN S)
      _ = U+V := by simp [hcard,φ]; field_simp
      _ = _ := hUV

end Zeta23.Step4Compression.Weighted.S2
