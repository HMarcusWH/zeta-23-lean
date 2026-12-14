# R3 GWIN: classical APVK and the first missing arithmetic bridge

**Date:** 10 December 2026. **Status:** paper/source audit; no Lean compilation or admission is asserted by this document.

## Finding

The exact fixed-modulus APVK proposition is a consequence of published unconditional mathematics. It is not a theorem already supplied by the inspected pinned Mathlib. The useful new implementation target identified in this audit is the arithmetic-progression prime-power correction. It proves an actual arithmetic estimate and discharges the theta-to-psi conversion required by the Thorner–Zaman alternative. It does not discharge either of the two analytic APVK premises in the existing quadratic selector.

The local Mathlib source used for this audit is exactly commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Eight relevant files were independently compared with that commit's Git blobs. All eight matched. See `pinned_mathlib_source_audit.json` for sizes, Git blobs and SHA-256 digests. Source inspection is distinct from authentication of compiled dependency objects.

## Published input and version

Koukoulopoulos, arXiv:1203.0596v3, Theorem 1.1, bounds the von Mangoldt progression error uniformly for reduced classes and `q ≤ (log x)^A`, with the VK exponent `3/5` and logarithmic denominator exponent `1/5`. Its constant is ineffective. Theorem 6.1 supplies the quantitative character estimate; Theorem 1.2 handles real characters. [K]

Proof dependency index: Lemma 2.2 (sieve), 2.3 (exponential sums), 2.4 (rough character sums), 3.1–3.3 (pretentious/Euler-product estimates), 4.1–4.3 (derivatives), 6.1–6.4 (orthogonality and cancellation of the principal pole), 6.5 (smoothed inversion), 6.6–6.9 (moment optimization and unsmoothing). The Section 5 proof of Theorem 1.2 uses primitive induction and the finite Euler corrections. This is a pretentious proof, not an already formalized zero-free-region black box. [K]

Thorner–Zaman, arXiv:2108.10878v2, Corollary 1.4, concerns the prime-only theta sum, assumes `q ≥ 2`, reduced `a`, and `x ≥ q^12`. Remark 1.5 gives the secondary term with **minus** sign, `−χ₁(a)x^β₁/(β₁φ(q))`; (1.7) bounds its multiplier by `0 < λ < 2`. The extra error is `x exp(−c₄ log x/log q)`, alongside VK decay. [TZ]

## Exact fixed-q deduction

Write

\[
V_c(x)=\exp\!\left(-c\frac{(\log x)^{3/5}}{(\log\log x)^{1/5}}\right),
\qquad
\psi_{q,a}(x)=\sum_{n\in[1,\lfloor x\rfloor]}[n\equiv a\pmod q]\Lambda(n).
\]

The repository proposition is

\[
\exists C>0\;\exists c>0\;\forall a\in\mathbb Z/q\mathbb Z,
\quad a\text{ a unit}\Longrightarrow
\quad\forall^{\infty}x,
\quad\left|\psi_{q,a}(x)-\frac{x}{\varphi(q)}\right|\le CxV_c(x).
\]

Fix a positive natural modulus `q`. Choose `A = 1`. The set of real `x` satisfying

\[
x\ge\max\{\exp(q),\exp(\exp(1))\}
\]

is eventually all of `atTop`. On this set `q ≤ log x`, both logarithms are positive, and the published theorem applies. Select a positive majorant for its Big-O constant; for example enlarge a nonnegative majorant to its maximum with one. Both constants are selected before `a`. A common threshold for all reduced classes is available from the uniform theorem, though the repository's `∀ a, ∀ᶠ x` order does not require that stronger uniform threshold.

For `x ≥ 0`, a positive integer `n` obeys `n ≤ x` exactly when `1 ≤ n ≤ floor(x)`. There is no prime-power deletion and no endpoint half-weight in this conversion. The summation set is literally the repository's `Finset.Icc 1 ⌊x⌋₊`. For a positive modulus, `IsUnit a` is precisely the reduced-class condition; choosing the standard representative recovers coprimality with `q`. The main term `(1 / (q.totient : ℝ)) * x` is `x / φ(q)` and `φ(q)>0`.

Thus the target's quantifiers and normalization fit the published result. No uniformity in an exceptional zero approaching one is inferred. No effective cutoff is needed for an existential eventual proposition. This is an ordinary mathematical deduction, not an implementation of the published theorem in Lean.

For the actual selector, apply the deduction independently at `q = P.N₀ * P.d` and `q = P.d`. The source `Zeta23Arithmetic/New/Data/Different.lean` defines `P.d_prime` and supplies `NeZero P.N₀`. Consequently both moduli are positive, and both are at least two for the Thorner–Zaman alternative. Their constants may differ. The exact receiver remains:

```lean
quadratic_primeError_selector_of_ap_vk (P : Parameters)
    (level : FixedModulusAPVK (P.N₀ * P.d))
    (quadratic : FixedModulusAPVK P.d)
```

The coefficient `A` is chosen after sufficiently large `T` in its literal interval `[0, exp T]`, while the moduli and analytic constants were fixed earlier. Nothing in this deduction changes that order.

## How much of the classical proof is present in the pin?

The following are exact source APIs, not claims that their inherited object files have been rebuilt.

| Obligation | Pinned API or inspected source | Assessment |
|---|---|---|
| Character orthogonality on reduced classes | `DirichletCharacter.sum_char_inv_mul_char_eq`, `Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean` | Present |
| Exact von Mangoldt residue-class expansion | `ArithmeticFunction.vonMangoldt.residueClass_apply` and `residueClass_eq`, `Mathlib/NumberTheory/LSeries/PrimesInAP.lean` | Present, with `[NeZero q]` and `IsUnit a` |
| Logarithmic derivative Dirichlet series | `DirichletCharacter.LSeries_twist_vonMangoldt_eq`, `Mathlib/NumberTheory/LSeries/Dirichlet.lean` | Present on `1 < Re(s)` |
| Analytic continuation | `DirichletCharacter.LFunction_eq_LSeries`, `differentiableAt_LFunction`, `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean` | Present, preserving principal-character exception |
| Imprimitive finite Euler factors | `DirichletCharacter.LFunction_changeLevel`, same file | Present, with positive levels and `χ ≠ 1 ∨ s ≠ 1` |
| Principal pole | `LFunctionTrivChar_eq_mul_riemannZeta`, `LFunctionTrivChar_residue_one`, same file | Present; main term must be retained |
| Nonvanishing on/above one | `DirichletCharacter.LFunction_ne_zero_of_one_le_re` and `LFunction_apply_one_ne_zero`, `Mathlib/NumberTheory/LSeries/Nonvanishing.lean` | Present; does not give a quantitative VK region |
| Abel summation | `sum_mul_eq_sub_sub_integral_mul`, `sum_mul_eq_sub_integral_mul`, `Mathlib/NumberTheory/AbelSummation.lean` | Present, with its own continuity/integrability hypotheses |
| Global prime-power correction | `Chebyshev.psi_sub_theta_eq_sum_not_prime`, `psi_sub_theta_le`, `Mathlib/NumberTheory/Chebyshev.lean` | Present |
| Sieve framework | `Mathlib/NumberTheory/SelbergSieve.lean` | Present upper-bound framework; not the quantitative two-sided fundamental lemma required in [K] |
| VK exponential-sum estimate | [K], Lemma 2.3 | No exact supplier found in inspected pin/project source |
| Rough character-sum estimate | [K], Lemma 2.4 | No exact supplier found |
| Uniform all-order log-derivative estimate | [K], Lemma 4.3 / equation 6.2 | No exact supplier found |
| Smoothed Perron/Fourier estimate and its quantitative unsmoothing | [K], equations 6.5–6.9 | General integration infrastructure is insufficient; exact chain remains unformalized |
| Siegel lower bound for varying moduli | [K], Theorem 1.2 | No exact supplier found; a fixed-q reconstruction could avoid requiring its uniform form |

The earliest *deep number-theoretic* missing estimate in the inspected dependency route is Lemma 2.3, the shifted exponential-sum bound. The preceding two-sided sieve lemma and the precise high-derivative combinatorial bound also need formalization or suitable replacement. At the endpoint of that route, the first usable quantitative analytic supplier still missing is the all-character estimate (6.2), not an elementary rearrangement of the final selector.

These are source-search findings, not a proof that no differently named theorem exists anywhere. The authenticated APIs listed above demonstrably do not supply the required quantitative estimate. Merely invoking nonvanishing on `Re(s) ≥ 1` cannot produce a specific subexponential error rate.

## Genuine new arithmetic ingredient: progression prime powers

Define the prime-only sum on the *same* finite interval:

\[
\theta_{q,a}(x)=\sum_{n\in[1,\lfloor x\rfloor]}
[n\equiv a\pmod q]\,[n\text{ prime}]\log n.
\]

For every natural `q`, every `a : ZMod q`, and every `x ≥ 1`, including nonreduced classes, one can prove

\[
0\le \psi_{q,a}(x)-\theta_{q,a}(x)
\le \psi(x)-\theta(x)
\le 2\sqrt{x}\log x.
\tag{PP}
\]

Here is the complete mathematical argument. For a prime `n`, `Λ(n)=log n`, so its difference summand vanishes. For a nonprime `n`, the prime-only summand is zero and the difference is `[n≡a]Λ(n)`. Von Mangoldt is nonnegative, so this is between zero and `Λ(n)`. Sum these pointwise inequalities. The resulting unrestricted nonprime sum is exactly `ψ(x)−θ(x)`. The last inequality is the pinned `Chebyshev.psi_sub_theta_le`. Its `Ioc 0 floor(x)` is the same natural-number finset as `Icc 1 floor(x)`.

This estimate is arithmetic and unconditional. It has no assumed PNT bound, no zero-free premise, no arbitrary error function standing in for the actual sum, and no new axiom. It can therefore be counted as a genuine missing-link result once it is compiled and audited, while keeping the main supplier open.

The existing attributed `Zeta23Arithmetic/Lib/Analytic/Primes/AuxiliaryPrimes.lean` already uses a global `ψ−θ` Big-O theorem inside a different L-series proof. That does not provide the explicit progression estimate (PP). The new lemma should import the pinned Mathlib APIs directly; it need not import or reattribute that arithmetic source.

### Consumption by the exact target

Suppose a future formal proof supplies the Thorner–Zaman prime-only estimate. The triangle inequality and (PP) then give

\[
\left|\psi_{q,a}(x)-x/\varphi(q)\right|
\le
\left|\theta_{q,a}(x)-x/\varphi(q)\right|
+2\sqrt{x}\log x.
\]

The R2 root `fixed_power_log_absorption` can absorb the final term with `C=2`, `β=1/2`, `B=1`, after identifying `sqrt x = x^(1/2)` on the eventual positive domain. Its existing proof must be reused, not counted as another new theorem.

For a fixed `q ≥ 2`, the extra Thorner–Zaman error equals a fixed strict power of `x`, since `exp(−c₄ log x/log q)=x^(−c₄/log q)` and `c₄/log q>0`. An exceptional contribution is bounded in absolute value by `x^β₁/(β₁φ(q))`, with fixed `0<β₁<1`. Both are handled by the same R2 absorption root. Choose the coefficient before the residue class; `|χ₁(a)|≤1` makes that choice uniform. The result is a common positive APVK majorant after summing finitely many errors.

This reduction clarifies exactly what (PP) accomplishes: it removes the theta-to-psi hypothesis from the proof chain. The prime-only VK theorem, its exceptional-character statement and any needed quantitative analytic prerequisites remain open in Lean.

## Exceptional character and effectiveness

The actual [K] proof uses a positive fixed-modulus parameter from the real-character values `L_q(1,χ)`. It should not be transcribed as though [K] directly asserted a single signed exceptional-zero summand. That explicit summand belongs to the [TZ] route.

For a reconstruction restricted to a fixed modulus, positivity and a finite minimum over the real nonprincipal characters could replace the uniform Siegel lower bound. On the paper level, real Euler factors are positive for `σ>1`; continuity yields a nonnegative limit at one; nonvanishing makes it strictly positive. Taking a finite positive minimum preserves the strict power saving. An empty set of real nonprincipal characters must be handled separately. This observation removes a need for *uniformity in q*; it does not prove any of the missing derivative or exponential-sum estimates.

## Scope boundary

This audit neither proves full-range S1/S2 nor qualifies Family003. In particular, a fixed-modulus VK estimate controls the quadratic signed selector after the already integrated reductions; it does not imply the complete small-tolerance first-scale populations or global signed-residue cancellation. Keep `RH_OPEN`, `C1_OPEN`, and `STEP4_INDEPENDENT_SUPPLIER_OPEN`.

## Sources

- [K] D. Koukoulopoulos, *Pretentious multiplicative functions and the prime number theorem for arithmetic progressions*, arXiv:1203.0596v3: https://arxiv.org/pdf/1203.0596v3. Published in *Compositio Mathematica* 149 (2013), 1129–1149, DOI https://doi.org/10.1112/S0010437X12000802. Theorem 1.1, Sections 2–6. Primary publication record: https://www.cambridge.org/core/journals/compositio-mathematica/article/abs/pretentious-multiplicative-functions-and-the-prime-number-theorem-for-arithmetic-progressions/9DBD8AD24A1E42CF6AC685EEE18628FF.
- [TZ] J. Thorner and A. Zaman, *Refinements to the prime number theorem for arithmetic progressions*, arXiv:2108.10878v2: https://arxiv.org/pdf/2108.10878v2. Corollary 1.4, Remark 1.5, (1.3), (1.7).
- Mathlib exact source: https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679.
- Exact target: https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23/Step4Compression/Analytic/GWIN/FixedConductorClasses.lean.
- Exact receiver: https://github.com/HMarcusWH/zeta-23-lean/blob/9f62bf89b4e86adcdfea155c2322859bed000bdd/Zeta23Arithmetic/Research/Step4Compression/Continuation/FixedConductorQuadraticSelector.lean.
