# Native theta/tensor plan audit — 14 December 2026

## Decision

The supplied native build package is an implementation specification with
unproved work packages. It is not a completed native spectral proof. The
proposed package graph is internally consistent, and the targeted review did
not identify a mathematical defect in the fixed-zero parameter arithmetic.
Neither conclusion supplies the missing tensor theorems.

The new source work in this review is deliberately narrow: eight scale and
margin lemmas, plus seven finite polynomial identities. These are useful
support for the printed route. They do not close P00, P04, P06, P10, T33,
either tensor comparison branch, C01, or RH. The supplied 69 package statuses
remain `OPEN_NATIVE_FORMALIZATION`.

## Inputs and provenance

The review read the user-supplied files and pinned primary upstream source.

| Input | SHA-256 |
| --- | --- |
| `BUILD(1).md` | `585d0296abd50691f9da1d8b67a7cd2d2daf549e6e314ca99cdcb05c5ddecd2d` |
| `WORK_PACKAGES(2).json` | `0275d0646c1b249fa1f454001e631702164e43e0edfb493984d4550458907dd3` |
| `Zeta23-Native-Proof-and-Build-2026-12-14(1).md` | `4ca628c64a1f8637e292fcf43b014689f138719c80b19a6fe74cb9f3541be6fa` |

The preserved host pins are Lean `v4.33.0-rc2` and Mathlib
`51e6992efd06126df61a496bebf8f49482a4e129`. The upstream comparison was inspected
at `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`; it instead pins Lean
`v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Upstream objects
from that epoch are not evidence of compilation in the host epoch.

Primary source receipts:

| Pinned upstream path | Git blob SHA | Finding |
| --- | --- | --- |
| [`lean/lean-toolchain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain) | `ba8ebf2dbaf6a668cd2a0e086186d6d569b69ff5` | Lean 4.34.1 |
| [`lean/lake-manifest.json`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lake-manifest.json) | `96a8aea368379c8c445bd622c6b98fde7659f45e` | Different Mathlib pin |
| [`Primes/Scale.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean) | `7e50607614a5d57d56b6ea177eff729edf6170f4` | Different scale and regularity definitions |
| [`Activation/Statement.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Statement.lean) | `bb419957f93a791c64e370e449174acd9f8b3791` | Eventual constant upper bound |
| [`Activation/Theorem.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Theorem.lean) | `e3d8b665ef42fbe7958329407a9c7b1ad982d9da` | Actual upper bound is five |
| [`Comparison/Gain.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean) | `590583285338f95b778c6c408d310d12e31b876f` | Admissibility and unbounded-gain quantifiers |
| [`Comparison/UnboundedGain.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/UnboundedGain.lean) | `75d6f83d0815b4d3e2c90fecaeef259f6149c000` | Constructive lower branch source entry point |

## Package graph and quantifier checks

A direct registry traversal found 69 unique packages, no missing dependencies,
and no edge violating the listed topological order. P10 has exactly P00--P09
as ancestors. T36's only P-series ancestor is P00; neither P10 nor T28 is an
ancestor of T36. C01 depends directly on P10, T18, T19, T28, and T36.

These are checks of the proposed graph. Actual Lean declaration closures still
need to establish the independence: absence of a proposed package edge is not
a kernel dependency audit.

The execution must preserve the following statement order:

1. Fix a hypothetical right zero and choose a positive small delta from its
   real-part displacement.
2. Obtain the geometric branch's independent lower threshold on q; choose a
   prime above that threshold before constructing the prime bands.
3. Keep q, the chosen zero, delta, and the density fixed while the scale grows.
   A uniform amplitude across all zeros is not required by the printed route.
4. Construct regular data and then prove PrimeExcess as a separate predicate.
   PrimeExcess is not a field of the regular-data structure.
5. Apply both comparison branches to the same actual family and the same H/J.
   A new functional for each tensor would weaken T18 and would not compose.

Targeted paper review checked the density transform's division sign, removal
of a conjugate zero pair, reality and nonzero amplitude, logarithmic band
count and spacing, and the fixed-zero exponent gap. No concrete defect was
found in these checks. This is not a formal proof of the analytic operations
or an audit of every hypothesis of all four papers.

## Required execution corrections and constraints

| Issue | Required handling |
| --- | --- |
| Treating the supplied route as already formalized | Keep all 69 proposed packages open until their full frozen contracts are proved. Finite support must have its own narrow status. |
| Reusing upstream interfaces as if they were the printed interfaces | Preserve the printed definitions. Port attributed source only after proving exact adapters or redoing the estimates. Do not silently substitute theorem names. |
| Upstream scale | Upstream uses fixed integer J, m = b^J, X = m²b^100, xi = 1/J, delta = 25/(J+50), and excess b/m. The printed route uses a = 1/2-delta, kappa = delta/1000, X = m^(1/a), and excess m^(-1+kappa). |
| Upstream regularity | The inspected source drops some printed gap conditions, permits touching intervals, and uses fixed exponent-100 buffers/counts. Any transfer requires actual implication lemmas. |
| Upper comparison | The inspected upstream theorem proves eventual gain at most five; its public statement permits an eventual constant B. This is not the printed limsup-at-most-zero contract. |
| Lower comparison | The inspected upstream theorem proves arbitrarily large gain with one fixed size constant. It does not expose the printed c_q sqrt(log m) rate. |
| Admissibility | The upstream source allows an output-height error C sqrt(log m). Carrying the statement to the printed route needs a matching allowance and the same C order. |
| Runtime compatibility | Keep the host pins; do not copy foreign `.olean` files or widen origin gates to admit incompatible objects. |
| Endpoint reuse | Do not import an upstream terminal that already establishes the critical line/RH into the native supplier graph. General low-level source may be reconstructed with attribution and a proof-term audit. |
| Qualification | A local successful elaboration is not two-stage stock/alternate-kernel qualification or a canonical publication authorization. Record those statuses separately. |

Several of these constraints are already anticipated in BUILD Sections 1, 3,
5, 6, and 8. The source inspection makes their concrete consequences explicit;
it does not assert that BUILD authorized a shortcut.

## Narrow source implemented in this stage

### Printed scale support

`ThetaPrimeBands/Scale.lean` defines the actual printed a, kappa, horizon X,
margin eta, and lower window Y. For beta > 1/2 it chooses
`min (1/2000) ((beta-1/2)/8)`, proves admissibility and a strict four-delta
displacement margin, and proves:

- positivity/smallness of a and kappa;
- positivity of `beta-1/2-delta-a*kappa`;
- `(2+60*kappa)*a < 1`;
- `X^a = m` at every positive real m;
- `Y^(-1/2)/eta = X^(-delta)`;
- `eta^2*Y = X^(2*delta)`;
- `X^(-(1-beta))/eta = X^(beta-1/2-delta-a*kappa)`.

This verifies the numerical parts without assuming a zero exists, constructing
regular bands, asserting any prime asymptotic, or importing a tensor theorem.
The exact eight public contracts were frozen in `Scale.contracts.md` before
their proof bodies. Root owns independent expected-statement fixtures.

### Actual finite polynomial support

`TensorComparison/Digits/FiniteIdentities.lean` uses the actual polynomial
`sum_{u=k}^{2k-1} choose(2k-1,u) x^u (1-x)^(2k-1-u)` from ERH Lemma 19.3.
It proves zero multiplicity, flatness at one, and expansion at an idempotent
for k = 2 and k = 3, plus the first Dwork slope difference. The claims hold
over an arbitrary commutative ring and are independently proved by finite
expansion and ring arithmetic.

The formulas are a subset of the actual retained generator
`round8/erh/controls/generate_erh_controls.py` from the supplied Round 8 archive.
The seven public contracts were frozen in `FiniteIdentities.contracts.md`
before implementation. No claim is made for all k, all Round 8 controls,
ordered windows, operator tags, or T33.

## Remaining critical path

The main work remains substantive theorem reconstruction: tensor foundations
and spectral comparison; T14 modular rational plane; T16 adelic height; T17
local envelope; T18/T19 common geometric and residue functionals; the actual
arithmetic and geometric bounds T28/T36; and the analytic prime-excess chain.
The final contradiction is short only after these suppliers are proved with
matching quantifiers and definitions.

At creation of this note, both new owned modules were pending compilation in
the restored pinned environment. Subsequent narrow elaboration succeeded for
both at the preserved host pins. The final runs emitted no errors or warnings;
their importable objects were produced in the private stage. A consumer's
`#print axioms` reports for all 15 public roots contain only the allowed
standard axioms `propext`, `Classical.choice`, and `Quot.sound` (the Dwork
identity uses only `propext` and `Quot.sound`). See the separate local-check
receipt and retained compile/axiom logs.

This local elaboration and axiom check does not supply independent expected
fixtures, alternate-kernel checking, two full dependency rebuilds, a source
epoch acceptance, or canonical qualification. Root owns those separate gates.
No protected source, terminal, package status, repository remote, or approval
policy was changed by this audit subagent.
