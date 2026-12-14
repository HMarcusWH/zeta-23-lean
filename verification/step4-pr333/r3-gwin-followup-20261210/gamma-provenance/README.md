# Original Gamma fixture successor-provenance proposal

This directory implements a **source-only, unadopted proposal** for the four
original Gamma expectation files whose reviewed current bytes differ from their
historical freezes. It preserves those original bytes, authenticates the exact
published repairs, and returns the original seven-route scope with a separate
successor-provenance record. The central qualifier, expected files, source lock,
contracts, candidate registry, seals and unit routes are unchanged.

The original `gwin-original` driver still raises
`ValueError: fixture freeze differs`. The proposal does not import, patch or
replace that function, change a freeze label, produce a stock receipt, or offer
an alternate path into stock/closure/kernel qualification. Adoption requires a
separate explicit central policy change. **RH, C1, Step 4 and the independent
closing supplier remain OPEN.**

## Source boundary

The baseline is `9f62bf89b4e86adcdfea155c2322859bed000bdd`, tree
`5065d9c3573765299fa37fc03ae72edc8f6b9a4d`. The reviewed source successor is
`95054745f3f510d528bde777fab0f15ddb7103bc`, tree
`44e6764aed1714e6679ba40aa0c998f19e922715`.

`manifest.json` binds those commits; all original freeze commits, published
repair commits and their direct parents; their raw commit and root-tree
SHA-256 digests; every fixture blob, byte length and SHA-256 digest; the exact
ordered replacement operations; nine central policy inputs; and the four
candidate modules supplying the seven original roots. Both baseline and
successor identities are recorded for every policy and candidate input.

The validator pins the exact manifest SHA-256:

```text
f0518f32def98969d54bee59ecf664512f06164165e82fc6ff119bb216743424
```

Changing a repair description, expected digest, original freeze, current
fixture binding or authority field makes that manifest unacceptable. A future
extension needs a separately reviewed version and corresponding validator pin;
this program has no switch for trusting a newly supplied digest or approving an
unknown repair.

This is content-addressed Git authentication against the named reviewed
history. It does not claim cryptographic signature verification of commit
authors or independently attest the hosting service. It performs no fetch,
cache acquisition, index update, checkout, commit or ref mutation.

## Exact repair history

All fixture paths below are under `verification/step4-pr333/expected/`.

| Fixture | Original freeze | Ordered published repairs |
| --- | --- | --- |
| `WeightedExpected.lean` | `3a868b8e27a159247391a1b691eb5886a42310fa` | `6b2e219f8984022e64e4c7126b36cc64a80ae158`, then `46e3063f8931354e04540e227074ed683371cc70` |
| `AdditionalWeightedExpected.lean` | `3a868b8e27a159247391a1b691eb5886a42310fa` | None; exact unchanged control |
| `GammaSuccessorExpected.lean` | `c3102a679e95b86591791a583947d233afebeaec` | `6b2e219f8984022e64e4c7126b36cc64a80ae158` |
| `GammaOriginalExpected.lean` | `45a67d38b20449dd2662a8bb7ba41c91a128189d` | `6b2e219f8984022e64e4c7126b36cc64a80ae158` |
| `RebaseExpected.lean` | `bbbeea9001d8cf784c70e217fa9afd24cc41951f` | `ad5f5905baec10993596b390f4c39ce026fbd488` |

Weighted's first repair adds `Zeta23.CCM` to the namespace opening. Its second
qualifies `zetaZeroConfig` as `Zeta23.zetaZeroConfig` in the S201 expectation.
The chain preserves the intermediate postimage, and the second repair accepts
that exact preimage only. Neither operation changes the GWIN01 mathematical
body.

The two Gamma files receive only the published spacing repairs in function
applications and adjacent comparison notation. Rebase adds the exact line
`open scoped Finset` after `open Real Set Filter Parameters`. Every operation is
an exact UTF-8 byte replacement with a positive occurrence count. Full lines,
line endings, ordering, preimages, postimages and each operation-list digest are
explicit in the manifest. There is no whitespace normalizer, regular-expression
rewrite, parser-based equivalence allowance or general namespace substitution.

The five `snapshots/original/*.lean.txt` files preserve original freeze bytes.
The five `snapshots/published/<commit>/*.lean.txt` files preserve each repair
postimage, including Weighted's intermediate state. These are evidence text
files, not additional imported Lean modules.

## What validation establishes

`validate.py` first authenticates the pinned manifest and the relevant Git
objects. It rehashes raw commit, tree and blob objects using Git's typed-object
encoding; binds selected commits and root trees to the manifest's additional
SHA-256 digests; and resolves file paths through the authenticated tree objects.
The original freeze must precede every repair, repairs must occur in the named
order, each published direct parent must supply the exact previous byte state,
and the final repair must precede the baseline. The baseline must precede the
reviewed successor, which must precede the current source HEAD.

Every published transition is recomputed from its exact preimage. Its result
must match the recorded postimage identities, preserved snapshot, and actual
published commit's file. The final state must match the baseline, reviewed
successor, current HEAD, live fixture root and central scope registry digest.
The unchanged AdditionalWeighted fixture must match its original freeze.

Path history uses `git log --full-history --simplify-merges`: inherited,
tree-identical merge bookkeeping is simplified, while content-changing commits
remain subject to the exact approved list. Any extra/reordered historical
repair, any fixture repair after the baseline, or any policy/candidate path
change after the reviewed successor is rejected. This also rejects later
content changes followed by reversion. Missing history objects, shallow graphs
and Git grafts are failures. Git replacement objects are disabled.

On the Round 3 composed history, the full-history view keeps two publication
or composition commits per named path even though the path is inherited byte
for byte from each commit's first parent. The exact policy-and-candidate list
is `3dc7023`, `fcb5e2c`. The exact post-baseline fixture list is `832323d`,
`3dc7023`. The validator checks the complete order, rehashes the named commits
and trees, verifies the retained Round 3 seal ancestry, and checks both sides
of every first-parent path edge against the original pinned bytes. An extra
or reordered history entry still fails. The original freeze-to-baseline
repair list and every repair's byte transition are unchanged.

The source checkout may be sparse. Current committed policy and fixture bytes
are authenticated from Git; an explicit `--fixture-root` supplies all live
policy, fixture and candidate files for comparison. Any of those files also
materialized in the source checkout must match. A separate read-only
`--history-repo` can supply already present historical objects absent from the
sparse checkout's object store. It cannot change the source HEAD. Lazy fetching
is disabled, and the validator records which store supplied the authenticated
objects. Symlinked input files and path escapes are rejected.

The proposal's structural scope validation reproduces the unchanged central
rules: exact epoch pins, original denominator 186, zero supplier promotions,
complete scope population, seven unique roots, five distinct fixtures, and
exact mandatory compact candidate/contract mappings. The central registry's
existing last-row candidate lookup is retained; its two historical duplicate
IDs outside GWIN are not silently reinterpreted. The fixture equality predicate
at the original freeze remains unsatisfied for four files, and the output says
so explicitly. Source HEAD, live inputs, manifest and snapshots are checked
again before output.

The nine pinned central inputs are:

- `integration-20261209/analytic/qualify.py`
- `integration-20261209/analytic/scopes.json`
- `integration-20261209/analytic/checks.py`
- `CANDIDATES.json`
- `CONTRACTS.json`
- `SOURCE_LOCK.json`
- `integration-20261209/UNIT_ROUTES.json`
- `qualify_shared.py`
- `m36_policy.py`

Their complete baseline/successor blob and SHA-256 pairs are in the manifest
and copied into each proposal output. This is a named-input source audit,
not an assertion that the entire working tree or dependency cache is clean.

## Running the isolated proposal

Run with Python 3.9 or later and Git 2.56 or later; the latter conservatively
requires the reviewed `GIT_NO_LAZY_FETCH` environment (the recorded execution
used Python 3.12.16 and Git 2.56.1). Use a new output file outside all
read-only input roots. Parent output directories must already exist.

```bash
python -B verification/step4-pr333/r3-gwin-followup-20261210/gamma-provenance/validate.py \
  --source-repo /path/to/reviewed-source \
  --fixture-root /path/to/full-current-fixture-tree \
  --history-repo /path/to/read-only-history \
  --output /path/to/new-evidence/proposed-gwin-scope.json
```

The source HEAD may be the reviewed successor or a descendant that preserves
the named inputs and required path history. This permits the proposal itself
and unrelated isolated research additions to be committed without repinning
protected source bytes. `--history-repo` may be omitted when the source object
store already contains all required history.

The output is constructed by the validator with schema
`R3_GWIN_PROPOSED_AUTHENTICATED_SUCCESSOR_SCOPE_V1` and status
`PROPOSAL_SOURCE_VALIDATED`. It retains the unchanged `scope_snapshot` and adds
`successor_provenance`; it does not edit the registry's fixtures in place.
Authority fields are factory-created: `central_adoption_required=true`,
`proof_acceptance=false`, `canonical_admission=false`,
`independent_supplier_admitted=false`, `central_guard_bypassed=false` and
`central_qualifier_modified=false`. Stock Lean, closure and alternate-kernel
states are all `NOT_RUN`. An existing output is never overwritten.

## Meaningful controls and unchanged rejection

```bash
python -B verification/step4-pr333/r3-gwin-followup-20261210/gamma-provenance/test_validate.py \
  --source-repo /path/to/reviewed-source \
  --fixture-root /path/to/full-current-fixture-tree \
  --history-repo /path/to/read-only-history
python -O -B verification/step4-pr333/r3-gwin-followup-20261210/gamma-provenance/test_validate.py \
  --source-repo /path/to/reviewed-source \
  --fixture-root /path/to/full-current-fixture-tree \
  --history-repo /path/to/read-only-history
```

The 33 controls cover the accepted source-only record, original freeze
preservation, unchanged control, full Weighted chain, unknown or reordered
operations, wrong preimage/count, altered postimage/blob/snapshot, modified
candidate/fixture/policy bytes, false real ancestry, incorrect published
commit/parent and original commit/tree metadata, unapproved repair history,
missing first Weighted repair, changed candidate mappings/freeze labels,
injected acceptance flags, unsafe paths/symlinks, and evidence overwrite.
Lower-level mutation cases exercise their intended individual guards; they do
not all stop at the manifest checksum. All trust guards use explicit exceptions,
so `python -O` cannot remove them.

The final control executes the actual unchanged central `scope('gwin-original')`
in a separate Python process and requires exit 1 at the original
`fixture freeze differs` guard. For that control, `--fixture-root` must be a full
existing checkout containing the central import dependencies and Git history.
The test never supplies modified source, globals or functions to that driver.
All mutations occur in newly created disposable directories; reference inputs
remain read-only. A successful control run establishes source-policy rejection
behavior, not mathematical validity or acceptance of any original GWIN root.
