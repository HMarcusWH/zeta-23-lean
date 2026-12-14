# Round 2 supplemental comparison sources

`SUPPLEMENTAL_ROOTS.json` registers **58 new theorem candidates and three new
expectation comparisons against existing S3 roots**. It changes no original
unit, expected file, or registry. All 61 comparisons remain
`NOT_RUN_ON_COMPOSED_HEAD` until fresh execution produces its own evidence.

The registry binds candidate and fixture bytes by both SHA-256 and Git blob,
records donor source revisions and fixture provenance, and preserves the
original 186-unit, 136-expectation, five-registry denominator. Donor evidence is
recorded separately from composed-head status. In particular, the two GWIN
support lemmas have donor stock/type/binder/axiom/closure/repeat results, while
the S34+ scalar has donor stock compilation with its exact consumer timed out.
No original obligation is discharged by these records.

## Generate a complete or narrow comparison packet

From the repository root:

```bash
python3 verification/step4-pr333/r2-integration-20261210/generate_probes.py \
  --repo . --out /tmp/pr333-r2-probes

python3 verification/step4-pr333/r2-integration-20261210/generate_probes.py \
  --repo . --out /tmp/pr333-r2-gwin-probes --scope gwin-decay

python3 verification/step4-pr333/r2-integration-20261210/generate_probes.py \
  --repo . --list-scopes
```

`--registry` selects an explicit registry file; the default is the neighboring
`SUPPLEMENTAL_ROOTS.json`. `--scope` may be repeated. Output must be a new
directory outside the source checkout. The generator rejects a changed source
or fixture hash, altered original denominator, duplicate/missing root, invalid
scope mapping, promoted claim, or changed comparator source.

Generation copies the 19 selected literal expectation files byte-for-byte to
stable `R2Expected.Fnnn` module paths. It writes one consumer per selected
scope, using the existing `intake_successor` rigid comparator and the analytic
binder-signature check. Each root gets:

1. An ordinary kernel receiving term for its literal expected proposition.
2. A theorem-kind check and rigid universe-arity/type comparison.
3. An explicit/implicit/instance binder-signature comparison.
4. An exact named `#print axioms` request.

Five separate comparator controls cover an accepted proposition, a wrong
proposition, an added hypothesis, a changed binder, and a universe-arity
mismatch. A negative source is an intended rejection only after execution
returns the recorded diagnostic. Missing imports, timeouts, or unrelated
elaboration failures cannot qualify a negative control.

The packet manifest records every generated file hash and the required
compilation order. **It always records zero stock checks, `proof_acceptance:
false`, and qualification phases `NOT_RUN`.** The Python generator never calls
Lean or downloads dependencies.

## Scope routing

All scopes use Lean **4.35.0**, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Scope | Comparisons | Required context |
| --- | ---: | --- |
| `s3-kernel-rank` | 1 existing root | Generic project helpers / Mathlib |
| `s3-actual` | 2 existing roots | Actual arithmetic stage |
| `physical-transfer` | 8 | Actual arithmetic stage, including the retained module-index definitions |
| `selected-scalar` | 1 | Mathlib |
| `selected-actual` | 9 | Actual arithmetic stage |
| `universal-clearance` | 3 | Generic project pivot helpers / Mathlib |
| `actual-clearance` | 8 | Actual arithmetic stage |
| `balanced-tolerance` | 4 | Actual arithmetic stage |
| `window-countermodel` | 6 | Generic project definitions and fixed-prime-tail helpers / Mathlib |
| `s1-obstructions` | 7 | Actual retained analytic/arithmetic stage |
| `s2-endpoint-generic` | 2 | Mathlib, including Tannery |
| `s2-quantization` | 4 | Actual retained prime-error definitions |
| `s2-growth` | 1 | Existing selected-prime polar/Landau support |
| `s2-endpoint-actual` | 3 | Actual cancellation receiver; all explicit premises retained |
| `gwin-decay` | 2 | Mathlib |
| **Total** | **61** | **58 new candidates + three existing-root expectations** |

“Generic” describes the mathematical import scope; some generic roots live
under `Zeta23Arithmetic` or import named project helpers. It does not certify
their dependencies or assert that all source files import Mathlib directly.

## Execute only in an authenticated compact stage

`qualify.py` now executes each of the 15 registered scopes. The Round 2 workflow
provisions a separate compact project, pinned runtime and pinned package source
for each scope and repeat. It runs **30 scope jobs** (`a` and `b`) followed by
**15 retained-artifact comparison jobs**, with at most three scope jobs active
in this workflow. The original qualification workflow keeps its own scopes.

The four phases are explicit:

```bash
python3 -B verification/step4-pr333/r2-integration-20261210/qualify.py stock \
  --repo . --head "$SOURCE_SHA" --scope gwin-decay --repeat a \
  --stage /outside/r2-stage \
  --source-receipt /outside/r2-compatibility/source-effective.json \
  --runtime-receipt /outside/runtime-evidence/authentication/runtime-receipt.json \
  --out /outside/r2-proof

python3 -B verification/step4-pr333/r2-integration-20261210/qualify.py closure \
  --repo . --head "$SOURCE_SHA" --scope gwin-decay \
  --stage /outside/r2-stage --out /outside/r2-proof

python3 -B verification/step4-pr333/r2-integration-20261210/qualify.py alternate \
  --repo . --head "$SOURCE_SHA" --scope gwin-decay \
  --stage /outside/r2-stage --out /outside/r2-proof

python3 -B verification/step4-pr333/r2-integration-20261210/qualify.py compare \
  --repo . --head "$SOURCE_SHA" --scope gwin-decay \
  --first /outside/repeat-a/r2-proof --second /outside/repeat-b/r2-proof \
  --require-alternate --out /outside/r2-repeat.json
```

The source and runtime receipts must come from the unchanged compact preparation,
runtime authentication and reviewed CountByIntegralChi compatibility steps used
by the workflow. The stock driver authenticates every current Step 4 source
against the committed head. Historical stage modules retain their original
preparation and explicit overlay provenance; they are not relabelled as verbatim
current-head sources. Independent fixture prerequisites are compiled before the
fixtures, and the fixtures precede their own selected candidate modules. The
candidate build plan includes registered support modules in dependency order.

The stock phase requires the complete literal type, universe, binder and axiom
reports. Comparator negatives must exit normally with code 1 and their intended
diagnostic; a timeout, signal, missing import or unrelated failure does not
qualify. All source and object variants retained for candidate modules, fixture
aliases and the consumer are hash-bound. Live checks also revalidate the pinned
runtime members and source/object bytes before later phases.

The closure phase exports the actual four-channel graph and requires every edge
to resolve, every root to have its exact theorem origin, every project origin to
belong to the finite compiled import cone, and all axioms to belong to the three
permitted axioms. Analytic scopes retain the independent analytic forbidden
routes, including the additional S1 required and forbidden inputs. Geometry
support keeps its retained arithmetic input scope; an audit of those inputs is
not a claim of independent M48 supply. Archived endpoint origins and compiler
trust escapes are forbidden across all scopes.

The alternate phase requires the unchanged bubblewrap/checker preflight and both
Nanoda and default-kernel acceptance. It retains challenge and actual-solution
exports and requires a separately exported invalid solution to fail the
forbidden-axiom check. A preflight failure stops the phase; there is no fallback
that removes the sandbox. CI records stock repetition before its separate
required alternate gate so that a later infrastructure failure does not erase
the narrower completed evidence.

Repeat jobs use identical logical source/output paths on different runners.
The comparison reconstructs the mandatory scope, fixture/control population,
source bindings and closure policy, checks the actual retained bytes and requires
identical candidate/fixture/consumer objects and closure exports. Cached package
objects remain explicitly identified as cached. Even when all these phases
pass, **independent dependency rebuilding is still unperformed and
`full_qualification` remains false**. No original unit or supplier is promoted.

Use the existing compact preparation and verification discipline. Compile the
copied independent expectation modules first, then fresh candidate modules at
their original logical paths, then the positive comparator control and the
intended rejection controls, and finally the scope consumers. Give Lean the
generated `source` directory as its module root and keep generated objects in
fresh external outputs. Use the same logical paths for a separate fresh repeat.
Never reuse an inherited candidate object as a fresh source check.

The generated manifest names source identities and the checkout head/tree. Its
per-file identities also cover an uncommitted composition; the recorded Git
head/tree by themselves do not certify the full working tree. A formal receipt
must name the eventual committed integration head and its authenticated stage.

After successful stock consumers, require the complete four-channel dependency
graph, per-root origin and allowed-axiom audit, intended controls, fresh repeat,
independent dependency reconstruction, and alternate checker. The S1 scope
retains its donor's explicit forbidden roots, forbidden origins and required
actual inputs in the registry. Source imports are not a dependency-closure
receipt. Generic source routing does not discharge actual arithmetic supply.

The S3 expectations are retrospective supplements for existing theorem bodies.
The GWIN expectation was independently authored after candidate creation and
before compilation, with no candidate proof read; it is not a historical
pre-candidate freeze. For S34+, the independent six-root diagonal expectation
is `R2SelectedDiagonalExpected.lean`; `SelectedDiagonalPriceExpected.lean` is
a candidate consumer and is not substituted for that expectation.

## Source-control tests

```bash
python3 verification/step4-pr333/r2-integration-20261210/test_probes.py
python3 -O verification/step4-pr333/r2-integration-20261210/test_probes.py
```

These tests exercise source binding, registry mutations, output isolation,
scope selection, copied fixture identity, and generated comparator controls.
They do not elaborate Lean or establish any new mathematical result.

`RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN` remain unchanged.
