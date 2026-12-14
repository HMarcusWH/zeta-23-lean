# Independent review: progression prime-power conversion

**10 December 2026 — R3 GWIN**

**Review status:** mathematical and literal-source review. No Lean compilation, exact-type-checker execution, dependency closure, repeat, alternate-kernel acceptance or scientific admission is asserted by this review. The qualification owner records those phases separately.

## Reviewed identities and independence

- Candidate: `Zeta23/Step4Compression/Analytic/GWIN/PrimePowerProgressions.lean`.
- Candidate SHA-256: `cbae5683e2f0928ec452fac0eec4840283543e7943bb41884d225a44e9033468`.
- Candidate Git blob: `411f6852b214a432a70ddcfa6daccc79798525ac`; 4,390 bytes.
- Independent fixture SHA-256: `a5beeb465376873c84828ad7aa46109b6b0d6289a30b73409f313cb9b4bcc7c7`.
- Independent fixture Git blob: `8ee545c6f8f0836a51163deab58210e9aa5016a4`; 2,101 bytes.
- Fixture freeze commit: `a2e7b4014ce77954071eeb564199c851e6e34153`, locally verified as a fixture/provenance-only commit before candidate authorship.

The reviewer authored the literal fixture from the supplied mathematical contract without reading a candidate proof. The candidate was written afterward by the implementation owner. This later review inspected the actual candidate, the already frozen fixture, the R2 absorption source and the actual `vkRate`/`FixedModulusAPVK`/quadratic-selector interfaces. The fixture imports no candidate module. Machine-readable identities are in `independent_review_identity.json`.

## Literal-source comparison

| Candidate | Independent expectation | Finding |
|---|---|---|
| `progression_primePower_gap_eq` | `R3PrimePowerExpected.gap_eq` | Same explicit `q`, `a`, `x`; after unfolding the two sum definitions, identical interval, class condition, nonprime condition and sign |
| `progression_primePower_gap_bounds` | `R3PrimePowerExpected.bounds` | Same explicit `q,a`, implicit `{x}`, explicit `1≤x` premise, lower/upper conjunction, coefficient `2`, square root and logarithm |
| `progression_primePower_gap_vk` | `R3PrimePowerExpected.vk_absorption` | Same implicit `{c}`, positive-`c` premise, absolute correction, exact exponent/denominator and eventual threshold before all `q,a` |

No unit condition or modulus-positivity condition was added. Neither would be necessary for this correction estimate. The arithmetic sums use `Finset.Icc 1 ⌊x⌋₊`, exactly as the eventual APVK target. In particular, the prime-only sum tests both class membership and primality; it is not an unrestricted theta sum and does not replace the residue class.

Literal-source agreement is not a substitute for the routed rigid expression, universe and binder audit. This review predicts agreement; only an actual executed checker can establish that phase.

## Proof verification on paper

Let `D(q,a,x)=progressionPsi q a x−progressionTheta q a x`.

### Exact finite identity

Both sums have the same finite interval. Subtract term by term. If `n` is outside the chosen class, both summands are zero. If it is in the class and prime, `vonMangoldt n = log n`, so the difference is zero. Otherwise the difference is the original nonnegative `vonMangoldt n`. This gives the candidate's exact nonprime sum with sign `psi−theta`.

The argument applies even to negative `x`, since then the natural floor makes the interval empty. It applies at modulus zero as well: the conditional class test still has its ordinary `ZMod 0` meaning. No analytic theorem is invoked.

### Uniform finite bound

Von Mangoldt is nonnegative, so the exact identity gives `0≤D(q,a,x)`. Pointwise removal of the class condition can only enlarge the remaining nonprime sum. The natural-number interval equality

`Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊`

then identifies this unrestricted sum with `Chebyshev.psi x−Chebyshev.theta x`, using the actual pinned `Chebyshev.psi_sub_theta_eq_sum_not_prime`. For `x≥1`, `Chebyshev.psi_sub_theta_le` bounds it by `2√x log x`.

This establishes a genuinely arithmetic estimate, independent of any PNT hypothesis:

\[
0\le D(q,a,x)\le2\sqrt{x}\log x\qquad(x\ge1).
\]

### Exact VK absorption and quantifiers

The existing R2 theorem is used at `C=2`, `beta=1/2`, `B=1`; its strict-power premise is discharged by `1/2<1`. Intersect its eventual set with `x≥1`. This intersection is independent of `q` and `a`. Only after obtaining `x` in that set does the candidate introduce `q,a`.

The lower bound permits rewriting `|D|=D`. The upper bound and `sqrt x=x^(1/2)` identify the real-analysis majorant exactly with the arithmetic correction. The logarithmic exponent becomes one without changing the exact VK expression.

Thus the new source does not re-prove or relabel the old real-analysis lemma. It proves that the actual arithmetic correction satisfies its hypotheses and yields the stronger uniform-over-moduli conclusion.

## Precise reduction of the existing APVK obligation

No wrapper theorem is added by this review. The following is the source-derived mathematical consumption argument.

In `FixedConductorClasses.lean`,

\[
\operatorname{vkRate}(c,x)
=\exp\!\left(-c\frac{(\log x)^{3/5}}{(\log\log x)^{1/5}}\right).
\]

This is the exact function appearing, expanded, in the new correction root. The actual `FixedModulusAPVK q` statement fixes `C,c>0` before all reduced classes and then asks for the eventual bound on `progressionPsi q a x−x/φ(q)`.

Suppose the remaining prime-only theorem eventually supplies constants `C,c>0` and

\[
\forall a\in\mathbb Z/q\mathbb Z,\quad
a\text{ a unit}\Longrightarrow
\quad\forall^{\infty}x,
\quad
\left|\theta_{q,a}(x)-\frac{x}{\varphi(q)}\right|
\le Cx\operatorname{vkRate}(c,x).
\tag{Remaining input}
\]

For each fixed reduced class, intersect that eventual set with the new correction root at the same `c`. The triangle inequality gives

\[
\begin{aligned}
\left|\psi_{q,a}(x)-\frac{x}{\varphi(q)}\right|
&\le |\psi_{q,a}(x)-\theta_{q,a}(x)|
  +\left|\theta_{q,a}(x)-\frac{x}{\varphi(q)}\right|\\
&\le x\operatorname{vkRate}(c,x)
  +Cx\operatorname{vkRate}(c,x)\\
&=(C+1)x\operatorname{vkRate}(c,x).
\end{aligned}
\]

The output constants are `C+1,c`, still chosen before the class. The arithmetic correction premise has been completely discharged by the new leaf results. The only analytic premise left in this reduction is the explicitly displayed prime-only progression estimate. Nothing is hidden in a synthetic error function or new axiom.

For the Thorner–Zaman route, the additional fixed-modulus strict-power and exceptional-zero terms must first be absorbed using the existing R2 lemma; see the separate literature audit. The sign of the exceptional term, its `beta<1` condition, the positive-modulus hypotheses and the published `x≥q^12` range remain required there. This review does not supply that missing theorem.

Once the remaining input is proved at both `q=P.N₀*P.d` and `q=P.d`, the exact existing `quadratic_primeError_selector_of_ap_vk` can consume the resulting two APVK propositions. The moduli, coefficient order, selected prime and fixed quadratic point remain unchanged.

## Negative-control rationale

### Wrong-sign control — false mathematical conclusion

A negative consumer should try to use `progression_primePower_gap_eq q a x` at the reversed conclusion `theta−psi = nonprime sum`. Require the actual type-mismatch diagnostic and a nonzero exit; a missing import, timeout, parser error or killed process does not count.

A concrete reduced-class counterexample is `q=3`, `a=1`, `x=4`. The class contributes the integers 1 and 4. Since `Λ(1)=0`, `Λ(4)=log 2`, and neither 1 nor 4 is prime,

\[
\psi_{3,1}(4)=\log2,\qquad\theta_{3,1}(4)=0,
\qquad\text{nonprime sum}=\log2>0.
\]

The reversed equation would be `−log2=log2`, which is false. This checks an actual sign boundary, not a numerically delicate approximation.

### Positive-domain extension — false mathematical conclusion

A negative consumer should replace `1≤x` with only `0<x` and attempt to pass that hypothesis directly to `progression_primePower_gap_bounds`. Require the intended hypothesis-type-mismatch diagnostic and a nonzero exit.

For any modulus and class, take `x=1/4`. The natural floor is zero, so both progression sums vanish. But `sqrt(1/4)>0` and `log(1/4)<0`, giving

\[
0=\psi_{q,a}(1/4)-\theta_{q,a}(1/4)
\not\le 2\sqrt{1/4}\log(1/4)<0.
\]

Consequently the weakened all-positive-`x` domain is genuinely false. The endpoint `x=1` is valid and gives zero on both sides, so it is a useful positive boundary consumer.

### Signature controls — separate classification

Changing implicit `c` to explicit `c`, or moving `∀ᶠx` after `q,a`, may be useful rigid-signature controls. They must be labeled signature/contract controls, not rejections of false mathematical statements. The corresponding propositions may still be true.

Do not use `c=0` as a purported false absorption control: the correction is eventually bounded by `x` when `c=0`.

## Qualification and claim boundaries

All statements above concern the source identified in this review. Subsequent source repairs need their own identities and, if material, a renewed review. The reviewer did not run Lean, write an adapter source module, edit the original source or fixtures, or promote any original GWIN unit. The qualification owner must retain the actual positive and negative consumer logs, full dependency graphs and phase-specific outcomes. `proof_acceptance=false` and `independent_supplier_admitted=false` remain mandatory until the complete gates and central admission are satisfied.
