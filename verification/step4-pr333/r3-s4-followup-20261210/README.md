# R3 S4 follow-up: proposed whole-source cost comparisons

**Six new candidates, three proposed scopes, zero qualified roots.**
`PROPOSED_SUPPLEMENTAL_ROOTS.json` is review metadata, not a registered scope
extension. Every proof/qualification phase is `NOT_RUN`, proof acceptance and
independent-supplier admission are false, and original-unit discharge is empty.
The original denominator stays **186 contract units / 136 expectations / five
registries**. The earlier nine-root R3 S4 map and all original files are preserved.

## Proposed roots

| Proposed ID | Root | Scope |
| --- | --- | --- |
| R3-04.10 | `Data.m48_raw_marked_cost_le` | `marked-source-cost` |
| R3-04.11 | `Data.IsMarked.m48_sharpened_hasType` | `marked-source-cost` |
| R3-04.12 | `Data.m48_level_price_le` | `source-price-budget` |
| R3-04.13 | `Data.m48_cost_ratio_affordable` | `source-price-budget` |
| R3-04.14 | `Data.m48_whole_source_index` | `whole-source-index` |
| R3-04.15 | `Data.m48_whole_source_family_index` | `whole-source-index` |

The first four declarations are in `S4/MarkedSourceCost.lean`; the last two
are in `S4/WholeSourceIndex.lean`. All three scopes require the actual arithmetic
source context, including the numerical statements whose parameter is `Data P`.
They are not Mathlib-only scopes.

The source calculation bounds the actual raw marked product at `jetCeil p` by
`(128 logB + 1) f a dim(Column) / p`, using the individual marked-operator type,
the actual marked fibers, and the admissible scale bounds. It preserves the
natural exponent and source `IndexDvd` certificate. The level is charged once
and bounded by `480 budget / logB^2`. The proposed whole-family composition
retains the original hybrid rational scale and obtains the displayed price

```
(128 / (3 logB) + 1441 / (3 logB^2)) * |t| * dim(Column) * budget.
```

The cap is chosen before the local place and twist. Local source exponents
and clearing matrices may depend on the place, as allowed by `IndexLe`.
The local source target intersects all permitted twist targets. Every finite
caller family remains in scope, including empty and dependent families.
The smaller determinant cost is not substituted for the scale's valuation
exponent, and the ordinary norm is not rescaled. No optimum physical quotient
index or independent closing supplier is asserted.

## Independent literal expectations

| Fixture | Local pre-candidate freeze | Proposed module alias |
| --- | --- | --- |
| `MarkedSourceCostExpected.lean` | `5bdf13d6e00af3718f0606117cad90ab8db8758b` | `R3Expected.MarkedSourceCost` |
| `WholeSourceIndexExpected.lean` | `5bdf13d6e00af3718f0606117cad90ab8db8758b` | `R3Expected.WholeSourceIndex` |
| `SourcePriceExpected.lean` | `8c8debd9b1ab913b72bce6d4dea2c6fb11318b5d` | `R3Expected.SourcePrice` |

All three files are unchanged from those freezes. The proposal records their
SHA-256 values and Git blobs, the literal expected definitions, and the current
candidate identities. The fixtures import neither new candidate module.

`WholeSourceIndexExpected.lean` imports the earlier `S4.UniversalSourceDepth`
support candidate. Its source identity is separately bound as a prerequisite;
its prior uncompiled/unqualified status is not promoted by this proposal.
Direct source dependency inventories are not transitive closure receipts.

## Generate comparison source only

From a checkout containing these exact files:

```bash
python3 -B verification/step4-pr333/r3-s4-followup-20261210/generate_proposed_consumers.py \
  --repo . --out /new/external/r3-s4-followup-checks
```

The output must be a new directory outside the repository. The command checks
the proposed source and fixture byte bindings, verifies each fixture against
its recorded local freeze, and writes:

- Three byte-identical expectation copies under the proposed aliases.
- Three consumers, with two receiving examples, exact type/universe/binder
  comparisons, and named axiom requests each.
- The established positive and four negative comparator control sources.
- An exact proposal snapshot, source-only reproducer, README, receipt, and
  complete member SHA-256 list.

All comparison and control Lean text is produced by the **unchanged** existing
R2 `load_comparator`, `consumer`, and `control_sources` functions. The old
`R2Probe` control module names and internal namespace are preserved. No comparator
algorithm is replaced, and `generate()` / `qualify.py` are not called.

The source-only script calls the unchanged R2 registry validator read-only to
record its rejection of this different proposal schema. The original validator's
61-root population, scope/count guards, registries, and qualifier are untouched.
These three scope names are absent from its scope table. Successful source
extraction therefore does **not** make either the original CLI or its execution
driver accept the proposal. Central review and an eligible execution path are
still required.

## Intended order; nothing below has run for these roots

1. Authenticate the pinned Lean 4.35.0 runtime, Mathlib commit
   `56a005855ea17e0b0958f73ec801ae140b0a1679`, and actual arithmetic stage.
   Prepare the independent fixture prerequisites with their source provenance.
   In particular the earlier `UniversalSourceDepth` support needs its own
   independent expectation and fresh candidate treatment before it can serve
   the whole-source fixture; no stale support object is a fresh check.
2. Elaborate the three copied independent fixtures before their own new
   candidate modules.
3. Elaborate fresh `MarkedSourceCost`, then `WholeSourceIndex` at their original
   logical module paths. The latter imports the former and the older support.
4. Run the positive comparator control first; then run wrong proposition,
   extra hypothesis, implicit binder, and universe arity controls in that order.
   Each negative needs normal exit 1 and its recorded intended diagnostic.
   A signal, timeout, missing import, or unrelated failure does not qualify it.
5. Run the three consumers and require all per-root exact type and binder
   markers plus complete allowed-axiom reports. Source text containing those
   requests is not evidence that they passed.
6. Complete the four-channel dependency/origin audit, fresh stock-kernel check,
   fresh repeat, independent dependency reconstruction, alternate checker and
   its required rejection controls under a reviewed scope policy.

The packet records direct import headers and intended ordering only. It is not
a completed build plan or dependency-closure result. Every phase remains
`NOT_RUN`; generated sources contain no `.olean` or checker export.

## Retained specialist inputs and scope boundary

The new source avoids direct invocation of the old final marked product cap,
final marked index, hybrid short-index, and final short-form suppliers. It still
uses the retained **individual B051/B052 marked-operator type**, actual marked
gauges/physical transfer, the level Fourier input, and prior source symmetry.
Their specialist obligations and transitive dependency cuts remain open.
This composition does not independently repair or admit those inputs.

Attribution remains Levent Alpöge / Claude / Anthropic, upstream
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.
Allowed axioms remain `propext`, `Classical.choice`, and `Quot.sound`.
`RH_OPEN`, `C1_OPEN`, and `STEP4_INDEPENDENT_SUPPLIER_OPEN` are unchanged.
