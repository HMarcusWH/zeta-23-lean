# R3 GWIN: final independent mathematical and evidence review

## Finding

The three new roots prove the actual arithmetic prime-power correction. Their statements contain no assumed progression estimate. They agree with the independently frozen, fully expanded expectations, and the recorded successful stock/type/binder/axiom checks and four-channel closure support that limited conclusion. The classical APVK supplier remains **OPEN_MATHEMATICS**.

Reviewed candidate: `repo/Zeta23/Step4Compression/Analytic/GWIN/PrimePowerProgressions.lean`, SHA-256 `cbae5683e2f0928ec452fac0eec4840283543e7943bb41884d225a44e9033468`. Its bytes equal the compiled snapshot in `evidence/primepowers/new-candidate-a/source.lean`. The expectation SHA-256 is `a5beeb465376873c84828ad7aa46109b6b0d6289a30b73409f313cb9b4bcc7c7`; its bytes equal the fixture frozen at commit `a2e7b4014ce77954071eeb564199c851e6e34153` before the candidate. This review changed no Lean source and ran no Lean compilation.

## Exact mathematical scope

Write \(\psi_{q,a}\) and \(\theta_{q,a}\) for the candidate's literal sums on `Finset.Icc 1 ⌊x⌋₊`, respectively class-indicated von Mangoldt weights and class-and-prime-indicated logarithms.

| New root | Proven content and actual hypotheses |
| --- | --- |
| `progression_primePower_gap_eq` | For every `q : ℕ`, `a : ZMod q`, and real `x`, the difference \(\psi_{q,a}-\theta_{q,a}\) equals the nonprime von Mangoldt sum in that class, with its positive sign. |
| `progression_primePower_gap_bounds` | For every such `q,a` and `1 ≤ x`, the difference is nonnegative and at most \(2\sqrt{x}\log x\). It drops the class condition using nonnegativity and then applies Mathlib's global Chebyshev bound. |
| `progression_primePower_gap_vk` | For each `c > 0`, eventually in `x`, **for all `q,a`**, the absolute difference is at most the exact unnormalized VK envelope. The eventual threshold precedes both quantifiers. |

No positivity of `q` or unit condition on `a` occurs in these roots. In particular `q = 0` is permitted: the finite sums and `ZMod 0` casts are meaningful, and the unrestricted nonnegative sum comparison still applies. This does not extend any published analytic progression theorem to modulus zero.

Let

\[
W_c(x)=\exp\!\left(-c\frac{(\log x)^{3/5}}{(\log\log x)^{1/5}}\right).
\]

For a fixed modulus, the remaining prime-only estimate must provide `C > 0` and `c > 0` **before** every reduced class, with eventual bound
\[
|\theta_{q,a}(x)-(1/\varphi(q))x|\le CxW_c(x).
\]
Intersecting its eventual set with the new correction bound and `x ≥ 1`, the triangle inequality gives
\[
|\psi_{q,a}(x)-(1/\varphi(q))x|
\le xW_c(x)+CxW_c(x)=(C+1)xW_c(x).
\]
Thus the precise source-derived reduction is `FixedModulusAPVK q` with **`C + 1, c`**, conditional on that prime-only estimate. Its constants retain the target's order; the target permits the eventual threshold to depend on the class. This is a paper-level reduction, not a newly added or compiled integration wrapper. The published prime-only theorem, its exceptional contribution and range adaptation still require formal suppliers. See `APVK_literature_and_formal_gap_audit.md` and `PrimePowerProgressions_independent_review.md` for the published proof chain, exact ranges and remaining ingredients.

The existing R2 theorem retains `0 < C`, `0 < c`, and strict `beta < 1`. The new application discharges these with `C = 2`, `beta = 1/2`, `B = 1`, retaining `c > 0`. Its existing boundary theorem is not a new result. Also unchanged are the original `FixedPowerTail` premises on both functions and the strict `1/12 < α` margin for the deterministic `24T` selector. The `43/48` specialization still requires both corresponding tail estimates. Direct byte comparisons against assigned base `9f62bf89b4e86adcdfea155c2322859bed000bdd` found `FixedModulusDecay.lean`, `FixedPrimePowerMargin.lean`, `FixedPrimeTail.lean`, and `FixedConductorClasses.lean` unchanged.

## What the evidence establishes

- `new-candidate-a/command.json`, `independent-fixture-b/command.json`, and `new-consumer-b/command.json` record exit zero. The successful consumer has all three exact-type and binder markers, enforces rigid universe arity, and prints only `propext`, `Classical.choice`, and `Quot.sound` for each root.
- All seven outcomes in `controls.json` have their intended exit and diagnostic. The wrong-sign and wrong-domain raw logs reject the actual altered contracts. The sign alteration is mathematically false already at `q = 3, a = 1, x = 4`; replacing `1 ≤ x` by `0 < x` is false at `x = 1/4`, where the sums vanish but the proposed upper bound is negative. Binder and universe controls test signature rejection; they are not claims of mathematical counterexamples.
- I independently reconstructed `closure-a.jsonl.gz` and checked it against `closure-audit-a.json`: 18,698 declarations; edge counts 161,191 type, 287,350 value, 2,646 structural, and 124,674 instance; no duplicate or unresolved declarations, forbidden references, unexpected axioms, or unexpected project origins. The bound root reaches the actual Chebyshev and von Mangoldt ingredients; the absorption root also reaches the unchanged R2 absorption theorem. The uncompressed graph hash is `389f0d20b3f66769dbad22d007a0888cc5eb61976577f08c96df8f46698afab6`. Detailed reconstruction and source/log-hash checks are in `final_review_checks.json`.

## No-overclaim checklist

- Count **three new arithmetic roots**; the two R2 roots are replayed support, not two additional discoveries.
- Preserve the first fixture and consumer attempts' `exit = -6` memory failures. The `b` attempts recover those phases; their names do not establish an independent repeat.
- Report fresh-repeat outcomes only from the owner's separate repeat receipts. This review does not certify that still-separate phase.
- The closure review authenticates the exported graph and its recorded source relationship. It is not an independent dependency rebuild, an alternate kernel check, or central compact-stage qualification.
- Keep `proof_acceptance = false` and `independent_supplier_admitted = false` pending the required gates and central decision.
- Do not claim a complete APVK theorem, admission of the original seven GWIN units, Family003 qualification, discharge of analytic tail assumptions, an upgrade from quadratic to deterministic linear windows, S1/S2 full-range progress, or a global RH consequence from these leaves.
