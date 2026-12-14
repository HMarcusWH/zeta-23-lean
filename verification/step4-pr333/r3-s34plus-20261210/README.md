# R3 S34+ — proposed cost-aware selected-family comparisons

Assignment base: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
This directory is an isolated source proposal. It does not amend the original
186-unit registry, its 136 frozen expectation files, the five original
registries, any source seal, or the 61-root Round 2 supplemental register.

**All eight new roots are `CANDIDATE_UNCOMPILED`.**
`proof_acceptance=false`; `independent_supplier_admitted=false`.
`RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN` remain unchanged.

## Mathematical contribution and boundary

`TwoTierSelection.lean` constructs a basis of a finite row pool which retains
exactly the rank of a specified shallow subset, and bounds its cost by
`rank(F) * tau + (rank(E) - rank(F)) * H`.
`SelectedTestedRowPrice.lean` tests one exponent per actual row and prime before
all places and twists, forms the nonuniform diagonal clearing matrix, sums
the prime-log prices, charges the level once, and consumes the literal old
exact-short cap. `CostedSelection.lean` selects within the actual short carrier
at one fixed `q,t`, keeps the original near-spanning inequality and sharp
ordinary covolume, and connects the two-tier bound to that exact-short receiver.

The actual shallow-rank and affordability hypotheses are not proved here.
The full multi-threshold minimum-cost formula is a separate paper derivation
in the handback, not a ninth Lean root. Every optimization claim is relative
to the specified finite carrier and rowwise diagonal certificate. No lower
bound for arbitrary local-matrix index is claimed.

## Independent expectations and honest provenance

The original parameterized proposition definitions were committed before
their corresponding proof bodies:

| Fixture | Pre-body commit |
|---|---|
| `expected/TwoTierExpected.lean` | `26394c227a22fda9f4a12ee70e70dc8044631836` |
| `expected/TestedRowPriceExpected.lean` | `597632f53acd7da7b76d195491ae7e502369475b` |
| `expected/CostedSelectionExpected.lean` | `5487518cfee27de4d5a71aea4455c7e3f23a81a3` |

The existing exact-type comparator expects a closed `Prop` constant. The three
`Closed*Expected.lean` files mechanically place the original binders under
`forall`, keeping their explicitness, order, and literal conclusions. These
closed serializations were produced **after** the candidates and are labelled
retrospective packaging in `PROPOSED_ROOTS.json`. The original pre-body bytes
are retained. Neither original nor closed fixtures import the new candidates.
No rigid type/universe/binder comparison has run.

## Source-only proposed consumers

`generate_proposed_consumers.py` authenticates the proposed source and fixture
SHA-256 identities, then reuses the unchanged Round 2 comparator serializer
and its positive/negative control sources. It neither invokes Lean nor relaxes
the frozen Round 2 registry validator. Central review must route any eventual
new comparison set.

Run with a new output directory outside the source checkout:

```bash
python3 -B verification/step4-pr333/r3-s34plus-20261210/generate_proposed_consumers.py \
  --repo . --out /tmp/r3-s34plus-proposed-consumers
```

This emits three independent fixture modules, two comparison consumers, and
the five existing comparator controls. Successful generation means only
`PROPOSED_COMPARISON_SOURCE_NOT_ELABORATED`.

## Exact qualification boundary

Target compact epoch: Lean 4.35.0 at
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
Permitted axioms remain `propext`, `Classical.choice`, and `Quot.sound`.

The first existing Round 2 scalar fixture (`R2Expected.F010`) was killed with
exit code -9 after 131.544 seconds, with an empty diagnostic log. The exact
resource cause is unknown. A separate narrow attempt at the new independent
two-tier fixture stopped with missing `Mathlib/Data/Complex/Basic.olean`.
Neither attempt reached a candidate. The canonical compact qualification
driver did not accept a prepared stage. Candidate compilation, rigid type
comparison, axiom audit, four-channel declaration closure, fresh kernel,
repeat, independent dependency rebuild, and alternate checker are unexecuted.

The handback evidence preserves raw commands, runtime authentication, logs,
all ten unchanged Round 2 root dispositions, the original seventeen-unit
ledger, finite mathematical controls, and source/fixture identities. A static
import census is not a declaration-level dependency proof. Finite controls
are neither Lean proofs nor arithmetic instances of the selected family.

## Next mathematical and formal tasks

For one original short candidate pool and one common `q,t`, bound the ranks of
the rows with small **combined** exceptional-prime cost. Show that its
rank-profile cost, or the explicit two-tier upper bound, plus the single level
charge is at most the unchanged cap. Do not select different rows at different
primes. Separately restore an authenticated compact stage and qualify the
independent fixture before attempting its candidate and exact consumer.

The strict selected-index receiver, aggregate budget, exact-long and positive
row inputs, compatible quotient receipt, and terminals keep their separate
qualification obligations. No universal S4 supplier is claimed.

Upstream attribution is retained: Alpöge / Claude / Anthropic;
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.
