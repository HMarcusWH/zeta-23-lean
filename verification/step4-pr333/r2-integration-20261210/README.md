# PR333 Round 2 composition — 10 December 2026

This successor composes all eight Round 2 deliveries over PR333's repaired
`3d57f323224c48385b47b13e04cab3b2bfb59f83` source. The assignments share baseline
`89c509ce4257c4ba5e19cd2c7c1ee93f423ca7c4`. The 57 donor paths are additive and
mutually disjoint. They do not collide with the eight concurrent M43, replay,
checker and seal changes between those two revisions.

The original **186 units, 136 frozen expectation files and five registries**
remain unchanged. All scientific claims retain
`RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN`.

## The eight source deliveries

| Lane | Published donor | Paths | New theorem candidates |
|---|---|---:|---:|
| R2-01 S3 | `b3ecadd1e20fe65a4b166869eae2575611ef01a9` | 3 | 0 |
| R2-02 B051/B052 | `2103ea9f22b455a2950ddaef22398a0066af734f` | 9 | 8 |
| R2-03 S34+ | `74d3b799f15f339cff337794e9a50b1a0dbc80e0` | 12 | 10 |
| R2-04 S4 | `ff60096024524d4025421bf0d8e4e92deddb4214` | 3 | 3 |
| R2-05 S34+.S | `b18b3f36621c408fad0c6c5c50f64047c75487a2` | 14 | 18 |
| R2-06 S1-N2 | `88cd1ebbf061e88ed5ac568dc982dc118b705fe4` | 5 | 7 |
| R2-07 S2 | `f0139079794441e5a5df73794e0dde5a50ae238b` | 8 | 10 |
| R2-08 GWIN | `4e630d40a2e04853333edddf08c04ae3e0e036f3` | 3 | 2 |
| **Total** | | **57** | **58** |

S3 adds three literal expectations for existing candidates. Those comparisons
are recorded separately from the 58 new theorem candidates. The central
supplemental registry therefore contains 61 comparisons. It does not insert
new entries into an original contract or reinterpret an original disposition.

The final source inventory adds 57 donor paths and 13 central integration or
workflow paths, with six existing classification and seal files updated. No
execution log or generated proof object is added to the governed source tree.

All 56 mathematical, fixture and other unchanged donor postimages are retained
exactly. The remaining path is S34+'s `finite_controls.js`: the final delivered
patch replaces a host-specific engine label and removes stale Python execution
status fields. Its delivered blob is
`4c46ee88d4f1f0e85f3b89124479ba8ebd6b0158`; its published predecessor is
`6585ee1482d76cf6a96f9355f07f3861ab9307ca`. The final local donor commit is
`9029d423d2c1f0ebcba45bfa56337fe9e1540ffc`. No mathematical, literal fixture or
checker body differs between that final delivery and the published S34+ donor.
`INPUTS.json` binds both identities and the authenticated delivery patch.

## What is connected

The physical-transfer candidates carry source-derived depths through the actual
scaled projected-row map, retaining the selected scale and rows. The selected
and universal determinant obstructions explain why ambient rank and a uniform
annihilator do not supply a cheaper price. The slack results quantify the
restriction on uniformly priced pivots and reduce balanced-population supply to
the original small-tolerance interval. These are construction-specific or
conditional statements; they do not falsify actual M48 normalization.

The S1 additions turn a surviving untwisted zero into energy, population and
unnormalized-snapshot obstructions. S2 adds residue quantization, a fixed-prime
arbitrary-amplitude obstruction and a conditional endpoint little-o argument.
GWIN adds fixed-power/logarithmic absorption and its strict linear-endpoint
boundary. No combination here constructs the missing selected prime, global
signed cancellation, complete-window population or arithmetic APVK supplier.

Cross-lane compilation does not need a new wrapper theorem: the delivered
modules already name their baseline receivers and same-lane dependencies.
Registering their exact roots and source cones makes those interfaces explicit
without changing theorem statements or silently adding hypotheses.

## Source authentication and classification

`INPUTS.json` binds all eight commits/trees, 57 paths and accepted postimages,
the starting PR head, frozen contracts and the one delivered metadata repair.
`check_composition.py` recomputes each donor's complete additive delta, rejects
path collisions, checks every accepted byte, verifies frozen contracts and
requires all eight donors and the starting PR head to be actual ancestors of
the composed head. It rejects deletion, unrelated additions and any prior-file
edit outside the six explicitly listed classification/seal files.

`SOURCE_CLASSIFICATION.json` records finite exact paths. The 17 new production
Lean modules receive `STEP4_UNQUALIFIED_SOURCE_CANDIDATE` roles on this composed
source. Existing classification rules and roles are retained. The source seal
still authenticates a complete finite path/blob inventory; no broad prefix
exception was added.

The arithmetic seal is constructed on the existing arithmetic lineage. The
publication-authored commit has exactly the new sealed arithmetic parent and
unchanged publication main as its ordered parents. The final source retains
the current PR head first and the eight donor heads as additional ancestors.
This preserves the original arithmetic/publication common-base check and the
actual fixture histories. The prior M43 repair and its exact replay bindings
remain unchanged. The retained Alpöge / Claude / Anthropic attribution and
the original `Data.short_forms` allowance are preserved.

## Supplemental verification routing

`SUPPLEMENTAL_ROOTS.json` gives exact candidate and literal-expected names,
source and fixture hashes, their provenance, generic/project scope, inherited
dependency restrictions and donor-reported phase status. `generate_probes.py`
authenticates these inputs and emits external fixture aliases, rigid type and
binder consumers, axiom probes and intended negative controls. See
[PROBES.md](PROBES.md) for the execution boundary and build plan.

The S34+ diagonal comparison uses `R2SelectedDiagonalExpected.lean`. The
similarly named `SelectedDiagonalPriceExpected.lean` imports the candidate and
is retained as a historical consumer, not used as an independent expectation.
GWIN's expectation is independently authored after the candidate and before
compilation; it is not labelled a historical freeze. S3's three new fixtures
are supplemental expectations for preexisting proofs.

The new workflow `.github/workflows/step4-pr333-r2-composition.yml` runs the
source gate, prior integration gate, exact source seals, classification,
rejection tests, delivered finite controls and probe generation. It then routes
all 15 supplemental scopes through `qualify.py`: fresh independent expectations,
candidate and consumer compilation, exact types and binders, permitted axioms,
complete four-channel dependency auditing, and intended rejection controls.
Two isolated runs retain their source, proof objects and closure graphs for a
byte comparison. Alternate-kernel qualification is a separate required gate;
a failed preflight is retained as a failure and is never bypassed.

The generated build plan follows actual imports, including supporting modules
needed by a narrow scope. These support builds do not add root comparisons.
Baseline S3 foundations used by geometry expectations are prepared before those
expectations, while each fixture remains independent of its own candidate.
The existing integrated qualification workflow retains all its original scopes.
New workflow source is an executable route, not a successful execution receipt.
Cached dependency objects do not establish an independent dependency rebuild,
and the runner does not promote original units or global claims.

```sh
python3 -B verification/step4-pr333/r2-integration-20261210/check_composition.py \
  --repo . --head "$(git rev-parse HEAD)" --out /outside/r2-source.json
python3 -B verification/step4-pr333/r2-integration-20261210/generate_probes.py \
  --repo . --out /outside/r2-probes
python3 -B -m research.RHRC.integration.documentation_combined.merge_all_scope --check
python3 -B -m research.RHRC.integration.documentation_combined.merge_all_scope --check-classification
```

Omitting `--head` from the source gate requests a labelled working-tree
preparation check. A sparse Git-object source inspection does not stand in for
the complete-worktree gate or canonical regeneration. Preserve all 77 active
canonical products and 16 protected shards; generated freshness has its own
existing workflow. All new execution receipts belong outside the governed
source tree and must identify the revision actually run.

## Qualification inherited from the handbacks

| Scope | Donor evidence | Composed-head consequence |
|---|---|---|
| Two GWIN support roots | Stock compilation, rigid types/binders, permitted axioms, 17,214-declaration closure and fresh repeat reported PASS | Source retained; no automatic transfer of acceptance |
| One S34+ scalar root | Fresh candidate/fixture stock compilation reported PASS; exact consumer and later import probe timed out | Stock-only historical evidence retained |
| Other 55 new roots | Candidate source present; no successful candidate compilation reported | Remain uncompiled/unqualified |
| Three S3 comparisons | Literal expectations added; candidate compilation did not start | No existing unit promotion |

An independent dependency rebuild and the required alternate checker remain
separate gates. The handbacks' storage failures, missing imports and silent
timeouts are not classified as mathematical counterexamples. This composition
does not convert finite arithmetic controls or generated Lean text into proof
acceptance.

## Delivery records and remaining inputs

The donor reports and evidence stay at their exact GitHub/Drive identities.
[EVIDENCE_SOURCES.json](EVIDENCE_SOURCES.json) binds all eight donor revisions
to 35 external artifact identities. Recovered files were rehashed and six
recovered ZIPs passed CRC checks. S1's pinned GitHub inventory and published
checksum file were read separately. These byte checks do not replay the proof
evidence or transfer its acceptance to this composition.
The original S1 evidence delivery is preserved at
`3c54ddbeb4c1ebbd5e9a6ad8e127f3a0eeaa1ace` under
`verification/step4-pr333/r2-s1-n2-20261209/delivery/`; it is not counted among
the 57 source additions. The S4 native handback preserves its full patch and
manifest appendices, while its standalone raw-log archive was not delivered.
These archival distinctions are independent of the authenticated source union.

The remaining geometry input is an affordable actual determinant/depth estimate
for the same scale and rows, with every original place, twist, caller-family and
signed aggregate quantifier retained. Selected-family supply and universal
M48 normalization remain distinct. The analytic input remains actual
small-tolerance population or selected-prime all-height cancellation; GWIN's
classical fixed-modulus APVK supplier and full Family003 qualification remain
open. No original supplier, terminal or global claim is promoted.
