# Provenance, theorem statements, and formal-check scope

## The attached bytes match the public release

All three supplied PDFs have the same Git blob hash and byte size as their counterparts in `openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. The comparison was made against GitHub's parent-directory metadata, using the Git blob hash of each local PDF. This verifies the actual attached editions, beyond matching titles or printed dates. `../corpus/SOURCE_MANIFEST.json` and `OFFICIAL_PDF_METADATA.json` preserve the evidence.

| Attachment | Pages | Exact public Git blob |
|---|---:|---|
| The extended Riemann hypothesis for Dedekind zeta functions | 145 | `6d405a2fb3399f6a47c2b7ce703a712a78b405cd` |
| Arithmetic tensor geometry | 104 | `cb65493f4f15f8bfd72137a14c37a96dae2e2c3e` |
| Adelic comparison for tensors and Hodge filtrations | 218 | `f0c06d5cc92f3feba11e4b48a36d86a559be1d62` |

ATG and ACH have a December 9 date printed inside the PDF, while their public edition directories say December 11. The exact-byte comparison resolves that apparent version ambiguity.

## The actual Lean statement was inspected

The saved `Main.lean` exports

```lean
theorem riemannHypothesis : _root_.RiemannHypothesis :=
  CriticalLine.riemannHypothesis dedekindZeta_criticalLine
```

It has no user-supplied RH premise. The preceding theorem constructs, for every number field, an entire pole-removed zeta function with nonzero value at one, equality with `(s - 1) * NumberField.dedekindZeta K s` for real part greater than one, and all open-strip zeros on the critical line. Its proof term invokes `critical_line_of_comparison` with the supplied prime, digit-prime, arithmetic-upper and gain-lower theorem constants.

`Rational.lean` proves that the rational Dedekind series agrees with Mathlib's Riemann zeta function on the convergence half-plane, transports the continuation by analytic uniqueness, handles the nontrivial-zero domain, and specializes to Mathlib's `RiemannHypothesis`. `FormalConjectures.lean` uses uniqueness of continuation to state ERH for every holomorphic continuation agreeing with the Dedekind series. This avoids applying Mathlib's Dirichlet-series definition at points where it has a junk value.

The separate `ComparatorChallenges/ExtendedRiemannHypothesis.lean` contains `sorry` placeholders because it is a challenge statement, not the submitted solution. Treating those placeholders as evidence that the actual proof has a gap would confuse two different files. The four saved solution/interface files contain no `sorry`, `axiom`, or `unsafe` declaration found by the recorded source inspection. This is a local text inspection of those four files, not a proof of the whole transitive closure.

## Published checks versus this session's checks

OpenAI's [formalization scope for family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) identifies classical RH and the Dedekind extension as covered endpoints. Michael Rubinstein's [University of Waterloo report](https://www.math.uwaterloo.ca/~mrubinst/openai_erh/) states that its December 12 check completed: 1,083 files compiled, axiom and comparator checks passed, and independent kernels accepted the exported proof. That report separates kernel acceptance from confirming the intended meaning of the formal statements. Those are attributed results of the published check, not a build performed in this workspace.

This session inspected the pinned source statements and their rational/continuation adapters. It did **not** compile the upstream 1,083-file closure, run Lean's kernel on it, or compile the new Mellin/Perron/Gram proof. The workspace probe found no `lean` or `lake` executable. The newly executed Encabulator certificates are listed separately; their domain is exact finite algebra, rational matrix inequalities, and source-bound control calculations.

The [family 382 scope document](https://github.com/openai/math/blob/main/lean/docs/382.md) expressly says its comparator statements do not cover the papers' general tensor bounds or the adelic comparison of Hodge filtrations. A formal check of the RH endpoint therefore must not be described as a new formal certification of every printed ATG/ACH theorem used by the alternative four-theorem Bridge route.

## Consequence for the closure claim

There are two different levels of dependence. The direct route imports the published classical-RH endpoint and combines it with our independently written source-specific analytic result. The bridge route instead imports ERH 4.2, 4.3, 5.5 and 5.6, together with their stated tensor-geometric dependencies, and uses the pinned bridge to obtain the same zero exclusion. Both give the requested energy upper bound once their respective external inputs are accepted.

The present result can be described as a completed analytic derivation of the upper bound **from an identified external zero-exclusion theorem**, with an independent audit of the proposed bridge interfaces. It must not be described as a newly kernel-verified, self-contained Encabulator proof of RH.

## Exact source locations

- [Main.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
- [Rational.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Rational.lean)
- [FormalConjectures.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean)
- [DedekindZeta.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DedekindZeta.lean)
- [Challenge statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean)
- [Missing Geom dependency](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026)

The companion source receipts preserve local SHA-256 values and the upstream pin. Third-party sources retain their original attribution and are supplied with the repository's Apache 2.0 license.
