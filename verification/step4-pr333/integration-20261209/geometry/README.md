# Final-source geometry qualification

This supplements the preserved donor checkers. It does not change frozen contracts,
candidate registries, original fixture files, or their historical receipts. All
commands bind the requested commit and tree to the clean checked-out HEAD.
Actions jobs should set `STEP4_SOURCE_SHA` to that checked-out source commit;
this explicit binding takes precedence over the synthetic merge commit that
`GITHUB_SHA` may identify for a pull-request event.

## Executable scopes

| CLI scope | Roots | Independent expectation | What a successful stock command establishes |
|---|---:|---|---|
| `generic` | 9 canonical + 3 compatibility | Preserved literal fixtures frozen at `f1dfeb2428a079a42f33edccc2e569dda79dc428` | Two fresh builds, exact types/universes/binders, allowed axioms, both full closure graphs, fresh stock kernels, matching fresh objects/graphs |
| `stock --scope scalar` | 5 S34 scalar helpers | Unchanged `JointBudgetReceiversExpected.lean`, freeze `5793b631385bc572190119453e1bfef29d4703e1` | Final-stage stock, rigid types/binders, axioms, closed four-channel graph and fresh stock kernel, directly consumable by `alternate` |
| `stock --scope s34` | 3 conditional joins | Preserved `JointReceiptCompatibilityExpected.lean`, freeze `5793b631385bc572190119453e1bfef29d4703e1` | Final-stage stock, rigid types/binders, axioms, closed four-channel graph and fresh stock kernel |
| `stock --scope m55` | 2 actual clearing wrappers + 1 actual local invariant | New `expected/M55ActualExpected.lean` | The same checks on actual-data applications, previously only configured for axiom reports |
| `stock --scope common-prefix` | 3 indexed constructors | Preserved `CommonPrefixQuotientExpected.lean`, freeze `853493979792613cf2985664b76de3a96502e52c` | The same checks retaining external period, fit and literal prefix identity |
| `stock --scope m55-core` | 2 natural-number arithmetic lemmas | Preserved `M55ClearingArithmeticExpected.lean`, freeze `13be9218945a27c878ad46d288a9e788db0885f7` | The same checks, additionally requiring Init-only candidate imports and closure origins |
| `stock --scope selected-budget` | 1 scalar aggregate | New `expected/SelectedPrefixBudgetExpected.lean` | The same checks for all 21 explicit binders, without selected-index existence |

These scopes contain **29 supplemental endpoints**. The scalar scope pins the
five-root repaired source blob `ff474133b3bb5353178a3df870ba49bc24754b33` and the
unchanged fixture blob `c13e87fac41ef576df235bab754c906253cab30b`. Its final-source
receipts use the same stock/alternate format as the other scopes. The historical
isolated scalar qualifier and receipts remain intact.

The new fixture files are **supplemental literal statements authored during
integration**, not historically predating freezes. The M55 fixture imports only
original GridMove and M55 type definitions and expands the actual clearing integer.
It does not import either candidate proof module. The scalar fixture imports only
Mathlib's real-number definitions. Every fixture is compiled before its candidate
proof modules; the actual fixture import cone is checked for proof-module leakage.

The original S34 geometric script retains its baseline-plus-two-file overlay mode.
This new gate instead requires the complete already integrated stage to match the
final HEAD's `s3-source.json`. It does not overlay a final-head theorem on the old
baseline and call that a final-head replay. The original common-prefix and Init
drivers also remain intact; their historical `replay_successor.py` byte bindings
are not loosened. The central driver authenticates the reviewed current helper and
the unchanged exact-comparison/closure helpers separately.

The `s34` scope also executes the original **S34.08 source comparison** without
adding it to the 29 supplemental endpoint denominator. It follows the frozen
mapping to `joint_short_completion_receipt` in `JointCoverageCompletion`, checks
its actual nominal `TaggedJointCompletion D tag` interface and implicit parameter
binder, and compares it against a separate expanded same-witness expectation.
That original nominal interface must fail the literal exact-type comparison;
the newer `joint_short_completion_compatibility` API must pass the corresponding
literal conditional statement. A second actual rejection control prevents the
supplied tag from being relabelled as tag existence. The existing split-tag control
checks that the literal compatibility statement retains one prefix/completion.

The resulting `s34-original-source-comparison.json` reports the missing advertised
target, the exact mismatch, and the required `M49TaggedReceipt D` input. The
nominal interface assertion deliberately refers to the source-defined carrier;
it is not passed off as an independent literal fixture. This comparison checks
the distinction between the two APIs; it establishes neither a counterexample
nor the existence of the arithmetic witness. The original root's full dependency
qualification is not supplied by this diagnostic subphase.

## Commands

From the clean final repository, prepare a separate compact stage and authenticate
its pinned runtime and package dependencies using the existing preparation flow:

```bash
bash verification/step4-pr333/qualify_s3_direct.sh prepare "$stage" "$prepare_out"
```

The owner of dependency setup must provide Lean 4.35.0 at commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. These drivers do not update dependencies.
Use a fresh stage with no project proof objects for each `stock` execution.

```bash
python3 -B verification/step4-pr333/integration-20261209/geometry/qualify.py stock \
  --scope s34 --repo "$repo" --head "$head" --stage "$stage" \
  --source-receipt "$prepare_out/s3-source.json" --out "$stock_out"

python3 -B verification/step4-pr333/integration-20261209/geometry/qualify.py alternate \
  --repo "$repo" --head "$head" --stage "$stage" \
  --stock "$stock_out" --out "$alternate_out"

python3 -B verification/step4-pr333/integration-20261209/geometry/qualify.py generic \
  --repo "$repo" --head "$head" --lean "$lean" --cache "$stage" \
  --work "$generic_work" --out "$generic_out"

python3 -B verification/step4-pr333/integration-20261209/geometry/qualify.py alternate \
  --repo "$repo" --head "$head" --stage "$stage" \
  --stock "$generic_out" --out "$generic_alternate_out"
```

Replace `s34` with another listed stock scope as needed. Run controls in both
normal and optimized Python:

```bash
python3 -B verification/step4-pr333/integration-20261209/geometry/test_qualify.py
python3 -O -B verification/step4-pr333/integration-20261209/geometry/test_qualify.py
```

For offline repeat comparison, the central capture command retains the fresh
objects whose hashes are in these receipts before the temporary stage disappears.
Stock `object_hashes` paths are relative to the stage; the exact probe object is
also under `out/objects`. Generic run receipts record their fresh objects relative
to `work/run-N/objects`, with graphs, probes and logs under `out/run-N`. Capture
binds these copies to the original receipts; preserving only the JSON summaries
is insufficient for independent readback.

The alternate phase requires the unchanged `checker-preflight.sh` sandbox and
the actual comparator. It exports all requested roots, requires the literal
Nanoda and Lean acceptance messages, and then requires rejection of a separate
solution export containing `sorryAx`. A missing tool/import, unavailable sandbox,
or an unrelated failure does not count as a successful negative control. Failed
phases save `FAILED_OR_BLOCKED` receipts and remain failed processes.
The forbidden-export control requires exit code 1, an axiom diagnostic naming
`sorryAx`, and the absence of the comparator's success marker.

## Evidence boundary

Each stock receipt records complete staged Lean-source hashes, compiler/package
pins, exact candidate/helper hashes, commands and exit codes, root comparisons,
axioms, object hashes, and the complete dependency graph digest. The graph's
allowed project origins are the authenticated actual import cone. That establishes
closure for these support/conditional roots; it is **not a strict independent
arithmetic-route exclusion certificate**. Retained arithmetic attribution remains.

The generic repeat reuses the same host and package cache. Its receipt explicitly
says that independent dependency repetition has not run. Actual stock scopes
also leave independent repetition open until separately checked. Package Git pins
and clean sources do not authenticate every inherited package object; that
limitation is explicit in the receipt. `--skip-fresh-kernel` is a diagnostic option
that leaves `fresh_stock_kernel=NOT_RUN`; central qualification should omit it.

S34.08 remains `OPEN_ORIGINAL_COMPARISON_NOT_DISCHARGED`: checking the useful new
`joint_short_completion_compatibility` theorem does not create the missing original
target or change its frozen registry entry. All original supplier and terminal
dispositions and `RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN` are preserved.
