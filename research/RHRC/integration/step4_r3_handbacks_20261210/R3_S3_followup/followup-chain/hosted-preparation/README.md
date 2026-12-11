# Exact-source hosted preparation

The three publication inputs in `PublicationPlan.json` are complete and bound to
proof/tooling commit `f5ac334fa0abf6cc567cb8df5ff13cf487718799`, tree
`5aa7ddaf8f4c6c945aedc62c17f75c464014812d`. No remote mutation or Lean execution
was performed in this preparation task.

## Publication inputs

The workflow file and `hosted_twopass.py` live in this directory. The third
input is the **parent-prepared** file:

`/workspace/scratch/a579a155ea87/followup-evidence/hosted-source/R3_S3_exact_source.bundle`

Its SHA-256 is
`40c18361fb9b7c991cb1f85629d6b4e69887509e0ff41ef35a8cb14c7635d92c`,
and it is 77,121 bytes. Its exact destination appears in the publication plan.
The separate local `hosted-source.bundle` and `BundlePreparation.json` here
were an exploratory bundle with a different advertised ref. They are **not**
publication inputs and must not be substituted for the parent bundle.

The workflow authenticates the literal bundle hash, verifies and imports the
original Git objects, detaches the exact source commit, checks its tree, and
requires a clean checkout. It copies the orchestration script and workflow
definition outside the checkout first, and authenticates the script against
the literal digest in the workflow. This leaves the frozen source HEAD and
original fixture ancestors unchanged.

## Minimal remote sequence

Refresh the own-branch ref and same-branch workflow runs immediately before
publication. The last read-only observation found the branch ref absent (404)
and zero push runs. Existing central direct run `48439190694` was still queued
on a different source. No existing push workflow branch pattern matches the
new isolated branch; the inventory is `existing-workflow-triggers.json`.

1. Create `research/step4-r3-s3-followup-20261210` at existing commit
   `3dc7023b9ba36c191204914470ff7b6e2a8484ba`. The new workflow is absent from
   that base, so creation is not relied on to launch it.
2. Call `github_create_blob` for each of the three publication inputs, using
   its specified encoding. Verify every returned SHA against the plan's
   precomputed Git blob SHA. No raw base64 needs to be displayed.
3. Call `github_create_tree` with base tree
   `c202f2b899d2bdff8096aa8169a6f816583a35b8` and the plan's three exact entries.
4. Call `github_create_commit` with parent `3dc7023b…`, the returned tree, and
   the supplied message. This workflow-definition commit is separate from the
   exact source commit restored by the bundle. Do not add `[skip ci]` to it.
5. Move only the own branch using `github_update_ref`, expected SHA `3dc7023b…`
   and `force: false`. This final push triggers the one matching workflow.
   Inspect a rejected lease before any retry; do not modify PR333/main.
6. Read back the branch, workflow commit, source/blob identities and run. Track
   the actual result and download its retained evidence before reporting PASS.

The remote tree needs only these three new files. All mathematical candidates,
literal fixtures and source qualification adapters are restored from the exact
authenticated bundle, so their local Git commit IDs need not be reconstructed
through an API that omits author/date fields.

## Exact execution and repeat

One serial job prepares the unchanged pinned runtime, compact source overlay,
fixed package revisions and original compatibility overlay. It runs all five
relevant source Python control suites normally and with `-O`.

Each pass uses unchanged R2 M47 stock/closure/alternate gates plus the reviewed
narrow adapter and a separate fresh stock replay. Then it runs direct4 stock
and closure, the metadata-only census of all 87 origins, actual7 stock and
closure, and the existing two fixed-scope fresh/alternate kernel adapters.
The original sandbox preflight, Nanoda/default comparison and intended invalid
axiom controls are all mandatory.

After pass A, the complete project source stages and proof evidence are moved
to an exclusive archive. Pass B is compiled in fresh source copies with no
project objects, using the same original absolute stage, fixture and evidence
paths. Package objects remain one stable external cache. Both complete passes
are then restored individually to their original paths and revalidated by the
actual unchanged drivers. Per-file inventories prove that archive and restore
did not alter the retained data.

The final comparison requires raw project source, packet source, every project
object, fixture/candidate/consumer object and closure hash to agree. It includes
M42/M47 project objects separately, the exact 87-origin output and its two extra
module objects. M47 also goes through unchanged `qualify.py compare` with
`--require-alternate`. No fixture filename or `.olean` normalization is used.

The workflow retains both passes' evidence and project objects. It excludes
the large shared package cache from upload. Pinning/acquiring that cache is
explicitly **not** an independent dependency rebuild; the resulting receipts
keep `independent_dependency_rebuild: NOT_PERFORMED`, `full_qualification:
false`, `proof_acceptance: false`, and no original-unit discharge.

## Verified preparation only

`KernelPythonControls.json` records an independent rerun of all 15 external
kernel adapter controls in normal and optimized modes. `HostedPythonControls.json`
records eight archive/fresh-path/receipt controls in both modes, YAML trigger
and binding checks, `bash -n` for all five shell blocks, and Python parsing for
all three embedded Python blocks. These are synthetic tooling controls, not
Lean or checker runs.

Independent integration review found no concrete interface or execution-path
defect. The reviewer checked the final script/workflow hashes, all test-log
hashes, parent bundle bytes, same-path archive logic and live source binding.
Its note is:

`/workspace/scratch/a579a155ea87/followup-rank/physical-draft/HostedTwoPassPeerReview.json`

SHA-256: `b8163e2b5e7e3660b7add0075cb0a17fb604c40b018d0a0f7f105cc915c2bb68`.
