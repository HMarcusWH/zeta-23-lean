# R3 S4: actual source filtration and common-scale price

Base: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
This isolated addition proposes nine supplemental candidates, not nine original
unit closures. All are **CANDIDATE_UNCOMPILED**. The original 186 contracts,
136 frozen expectation files, five registries, seals and toolchain pins are
unchanged. No independent M48 supplier or RH admission is asserted.

## Actual source filtration

`S4/UniversalSourceDepth.lean` uses the actual covariance
`projectedPoincare s = m47RowRep s ∘ projectedPoincare 1`.
It proves equality of the scaled source kernels for every rational q, including
zero. More strongly, the actual theta-integral source preimages agree for every
translate: the finite `groupLift` is integral, and `iota_principalRep` together
with `weylGauge_mul` preserves the local theta-integral row module. Complex
linear invertibility alone would not prove this arithmetic statement.

The R2 marked-source depth can therefore be chosen once before all translates
and allowed multifold twists, at fixed place and full mark. It remains a least
depth in the sufficient marked-source lattice plus the actual kernel, not the
minimum physical denominator. The fourth root keeps the actual joint map
`F_t((phi_s)) = sum_s f_s(phi_s)` and proves that the product marked lattice plus
`ker F_t` maps to integral rows. This preserves cross-translate cancellation,
including empty t and dependent tuples.

These are statements about the entire actual source. They do not prove a
uniform total depth mass or identify a discrete Smith profile. The coefficient
ring is the actual valuation ring from the embedding into C_p; it has not been
identified with a DVR in which p is a uniformizer. Different translated image
modules are not asserted equal, and the translate charge cannot be deleted
merely because their source preimages agree.

## Common-scale price

Let R be the sum over `nonsplitPrimes ∪ {N}` of
`(retainedScaleExponent - hybridScaleExponent) * log p`.
`S4/CommonScaleBudget.lean` retains the exact hybrid logarithm, generalizes the
ordinary norm comparison to any explicit real credit C, and derives

`0 ≤ log d ≤ R ≤ (2/3) * budget`.

At an eligible prime, the floor-minus-ceiling gap is at most
`2 * loss - m * collisionSum ≤ 2 * loss`; elsewhere the credit is zero. Summing
uses the original allowed-loss estimate. N contributes no credit and keeps its
separate Fourier charge. No old final marked-index theorem is a proof input to
these new bodies; complete transitive qualification is still required.

For q with exact hybrid logarithm, replacing q by c*q for a positive integer c
has ordinary logarithmic cost `log c`; the squared norm costs `2*log c`.
`log c ≤ R` is a sufficient condition for this rescaling to stay within the
original ordinary norm cap. It is not claimed to characterize every possible
unused slack in that norm estimate.

At the served fixture d=9239 and p=535919, every local shift u affordable from R
leaves the sufficient uniform-clearance formula above

`(logB^41 - 5/3) * budget < (m48ProjectedClearance p - u) * log p`.

Natural subtraction is used. A second root obtains the affordability premise
from `p^u ∣ c` and `log c ≤ R`. This is a new obstruction to spending all canonical
hybrid exponent savings on the uniform-clearance construction. It is **not** a
lower bound for the actual optimal determinant, an identification of the actual
lattice with the R2 diagonal model, or a counterexample to existential M48.

## Fixtures and proposed map

The independent fixtures import baseline definitions and statements, not their
own new candidate module. They were locally committed before candidate authorship:

| Fixture | Local pre-candidate commit |
|---|---|
| `UniversalSourceDepthExpected.lean` | `d5d0f7e17647278ed8bb3dbdf95ddfe5a73a14a4` |
| `expected/CommonScaleBudgetExpected.lean` | `6bff0f673b8444035bbde51d4a2e942b9af5f254` |

A temporary executor outage prompted exact cloud republication of these
fixture trees. The recovery commits are recorded separately in the proposed
map. They were published after candidate authorship and are not represented as
new pre-authorship freezes. Both reconstructed trees match the local frozen
trees exactly.

`PROPOSED_SUPPLEMENTAL_ROOTS.json` binds all nine candidate names, literal types,
source blobs, SHA-256s, intended dependencies and unresolved phases. Its IDs and
scopes are proposals for central review; the frozen Round 2 registry and its
population checks are not edited. Comparison-source preparation reuses the
existing `generate_probes.consumer`, `control_sources`, and analytic rigid
type/binder comparator functions. It does not change the existing qualifier or
declare an unexecuted root accepted.

## Controls and qualification

The existing Round 2 `universal-clearance` generator and normal/optimized finite
controls were run. The independent Lean fixture and even the positive Lean-only
comparator diagnostic were killed without diagnostics or objects. Those are
execution failures, not rejection of a proposition. No candidate compile,
exact-type, axiom, closure, repeat, independent dependency or alternate pass is
claimed. Raw evidence is delivered separately, outside governed source.

Run the new bounded controls with:

```bash
python3 -B verification/step4-pr333/r3-s4-20261210/test_research_controls.py
python3 -O -B verification/step4-pr333/r3-s4-20261210/test_research_controls.py
```

They use exact rational finite models for rounding, scale price and integral
translation, plus countercontrols for omitting the cost or confusing field
invertibility with lattice preservation. They instantiate no actual `Data` and
prove no Lean theorem. In particular, identical single-translate preimages do
not remove the determinant cost of the union of translated images.

## Smallest remaining arithmetic obligation

At fixed q, obtain an actual bound for the source quotient at the identity
translate, uniformly before the places and permitted twists. With
`M = span embValRing D.integralRamified` and the actual theta-integral row module
N, a sufficient source-level input is

`IndexDvd M (N.comap f_1) (p^E_p)`.

Covariance and existing `IndexDvd.sup` then handle every finite t with charge
`|t| * E_p * log p`. A uniform source-level E_p is sufficient and stronger than
the literal M48 quantifier order: the original index charge may depend on the
caller family, but must precede place and twist. Sum the actual served charges
with the level Fourier charge exactly once and use zero on the proved unmarked
class. The new equalities supply no estimate of that sum. S4.05/S4.06 and the
independent terminal remain open; the existing full-Gram completion is the
unchanged conditional receiver.

Attribution: Levent Alpöge / Claude / Anthropic;
`lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.

`RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN`.
