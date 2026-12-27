module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Zeta
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Continuation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.RiemannReal

/-!
Adapted from OpenAI's Primes/Theorem.lean under Apache 2.0. See NOTICE.
Keep just the residue, selection and rounding argument for one supplied
right-hand zero. The normal closure and digit prime precede the witness.
-/

namespace Zeta23.NativeTensor
open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

section
open IntermediateField in
private lemma exists_top_field (k : Type) [Field k] [NumberField k] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      Nonempty (k →+* K) := by
  let K := normalClosure ℚ k ℂ
  have : IsNormalClosure ℚ k K :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal ℚ K := IsNormalClosure.normal (K := k)
  exact ⟨K, of_module_finite ℚ K, ⟨⟩,
    ⟨((normalClosure.algHomEquiv ℚ k ℂ).symm IsAlgClosed.lift).toRingHom⟩⟩

variable {K : Type} [Field K] [NumberField K]

/-- Restrict to scales with `b` a power of `q`, apply the rounding theorem
and assemble a regular scale at each sufficiently large such point. -/
private lemma frequently_of_smoothed
    (q : ℕ) (hq : 1 < q) (P : ScaleParams) (g : Gal(K/ℚ))
    {r : ℂ → ℂ} (hr : PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K))
    (hs : ∀ᶠ b : ℕ in atTop, ∃ H, RegularH b (b ^ P.J) P.c H ∧
      Smoothed b (b ^ P.J) q H (Module.finrank ℚ K) (primeWeight g)) :
    ∃ᶠ s in Scale.large q P, s.Excess g⁻¹ := by
  rw [Scale.large, frequently_comap, frequently_atTop]
  intro b₀
  obtain ⟨t, ⟨⟨h₀, h₂⟩, H, hH, hsm⟩, hround⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually <|
      (((eventually_ge_atTop b₀).and (eventually_ge_atTop 2)).and hs).and
        (round_statement q P.J hq P.J_large)).exists
  obtain ⟨L, core, hL, hex⟩ := hround H _ _ hH.subset hr.nonneg hr.le hsm
  refine ⟨_, h₀, ⟨_, _, t * P.J, h₂, rfl, (pow_mul ..).symm, L, core, H, hL, hH⟩, rfl, ?_⟩
  rwa [Scale.Excess, inv_inv]

variable [IsGalois ℚ K] {k : Type} [Field k] [NumberField k]

open scoped Classical in
/-- Residue formula for any embedded field; at the pole `meromorphicZeta` returns zero. -/
private lemma residue_sum_zero_iff [Fintype Gal(K/ℚ)]
    {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (Module.finrank ℚ K))
    (i : k →+* K) {f : ℂ → ℂ} (hf : IsContinuation k f)
    {z : ℂ} (hz : 1 / 2 < z.re) :
    (∑ g, if ∀ x, g (i x) = i x then r g z else 0) = 0 ↔ meromorphicZeta f z ≠ 0 := by
  have h := congrArg (· = 0) ((frobZeta i hr).unique (zeta_hasResidues hf) hz)
  have hd : Module.finrank ℚ k ≠ 0 := Module.finrank_pos.ne'
  simpa [hd, WithTop.untop₀_eq_zero, hf.order_ne_top,
    (hf.meromorphicNFAt z).meromorphicOrderAt_eq_zero_iff, eq_iff_iff] using h

private lemma excess_of_zero
    (i : k →+* K) (ha : FrobAnalytic K)
    {f : ℂ → ℂ} (hf : IsContinuation k f) {ρ : ℂ}
    (hl : 1 / 2 < ρ.re) (hu : ρ.re < 1) (hz : f ρ = 0)
    (q : ℕ) (hq : 1 < q) :
    ∃ (h : Gal(K/ℚ)) (P : ScaleParams), ∃ᶠ s in Scale.large q P, s.Excess h := by
  classical
  let := Fintype.ofFinite Gal(K/ℚ)
  choose r hr using ha
  -- Some Frobenius Dirichlet series has a pole.
  have hpole : ∃ g, r g ρ ≠ 0 := by
    by_contra! h
    exact (residue_sum_zero_iff hr i hf hl).mp (by simp [h]) (by simp [meromorphicZeta, hz])
  obtain ⟨g, hpole⟩ := hpole
  -- For the sign choice at real poles.
  have hsum (x : ℝ) (hx : 1 / 2 < x) (hx' : x < 1) : ∑ g, r g x = 0 := by
    obtain ⟨G, hG, -⟩ := existsContinuation ℚ
    have h : meromorphicZeta G x ≠ 0 := by
      rw [hG.meromorphicZeta_eq_riemannZeta (by exact_mod_cast hx'.ne)]
      exact riemannZeta_real_ne_zero (by linarith) hx'
    simpa using (residue_sum_zero_iff hr (algebraMap ℚ K) hG (z := ↑x) hx).mpr h
  -- Select a weight using the explicit formula and round to bands.
  have hs := selects (d := Module.finrank ℚ K) (Gaussian.explicit hr)
    (fun g => by rw [(hr g).boundary 1 rfl, ite_eq_left rfl])
    (fun g _ => (hr g).conj) hsum ⟨g, ρ, hl, hu, hpole⟩
  obtain ⟨J, hJ, h⟩ := ((eventually_ge_atTop 100000).and hs).exists
  obtain ⟨g', c, hc, h⟩ := h q hq
  exact ⟨g'⁻¹, ⟨J, hJ, c, hc⟩, frequently_of_smoothed q hq _ _ (hr g') h⟩

end

/-- Turn the zero detected at a failed native tolerance into frequent
excess at a single automorphism and a single set of scale parameters. -/
public theorem prepare (t : ℝ) (ht : 0 < t) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Chebotarev K ∧ ∃ (Q : DigitPrime K), 1000000 ≤ Q.q ∧
        ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + t < ρ.re → ρ.re < 1 →
          ∃ (g : Gal(K/ℚ)) (P : ScaleParams),
            ∃ᶠ s in Scale.large Q.q P, s.Excess g := by
  classical
  obtain ⟨K, _, _, i⟩ := exists_top_field ℚ
  have ha := frobAnalytic K
  obtain ⟨Q, hq⟩ := hasDigitPrimes K 1000000
  refine ⟨K, inferInstance, inferInstance, inferInstance, chebotarev K ha,
    Q, hq.le, ?_⟩
  intro ρ hz hρ hu
  have hl : 1 / 2 < ρ.re := by linarith
  have hne : ρ ≠ 1 := by
    rintro rfl
    simp at hu
  obtain ⟨f, hf, _⟩ := existsContinuation ℚ
  have hzero : f ρ = 0 := by
    rw [← meromorphicZeta_zero_iff hne, hf.meromorphicZeta_eq_riemannZeta hne, hz]
  exact excess_of_zero i.some ha hf hl hu hzero Q.q Q.prime_q.one_lt

end Zeta23.NativeTensor
#print axioms Zeta23.NativeTensor.prepare
