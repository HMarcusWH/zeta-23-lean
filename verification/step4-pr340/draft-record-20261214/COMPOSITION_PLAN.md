# PR340 authenticated composition and qualification draft

> Draft review record. The implementation is now retained on the isolated preview branch; read REPAIR_CAMPAIGN_HANDOVER.md for the later published candidate and live-work instructions. This file is not a qualification receipt.

## Status

The original research history and all 273 changed paths have been authenticated. The draft composition validator, qualification adapters, ten workflows and 55 Python controls are complete enough for source review. The controls pass with ordinary and optimized Python; the workflow files parse as YAML. The 24 implementation files are committed at their intended repository paths on `ops/pr340-composition-preview-20261214`, recorded at `dcc936b7fcddbe909d4999eeee80a12fdf417e60` before the fixture correction. The `draft-record-20261214/` directory contains review records only. The preview has not been configured or sealed as an accepted composition. The three original Lean modules remain byte unchanged; full combined qualification is outstanding.

The draft deliberately leaves the repaired predecessor commit, tree and policy digest at zero. Its own policy digest is also zero. It rejects execution until a concrete, qualified repaired predecessor is selected. The successful collision-construction exercise against the historical `ec86059a0888c40935cc4439c68841af20e03b17` source is a prototype only. It must not be used to substitute that historical head for the final qualified PR333 parent.

## Authenticated research inputs

The original PR340 head is `22f55b2e145b5b2c665d023a842163ef700ed67e`, tree `ca887788558d32af451a8340f8c53c139eb5de67`. Its original local-source policy digest is `e965e0f91a15baed9aaf2582bf39e0fb3232dba7916c27aa36c97cf6ec76cc8f`. It descends from PR333 head `d50f2d2131e7ea8579773dffb3b2b1ada46a4101` through these ten exact commits:

1. `6f5ce1176e24318a6fb45ce51a22b02a421fa905`
2. `80c96ca966840a52b69e89ea35f5ffe238b97a6a`
3. `7f18f7cb4066a1837740f3c6b7491fbd575ca9a0`
4. `35137e965b8f463304a1c39f150bc6beeb76ab4a`
5. `5dc6dad4bce4b1fe1da777c2675132d31b324e95`
6. `fbd709b59a68254afde03470072449ed5ec35063`
7. `5774053f87531ae3a71701164fbbfeafbb82bce5`
8. `45fb1d66755958bf5b1eb91840dc40c7f8334e84`
9. `6a447779cdcfbeb2d7513f2f4e2993065aeb4244`
10. `22f55b2e145b5b2c665d023a842163ef700ed67e`

`inventory.json` records all path, mode, Git blob, size and SHA-256 identities. The authenticated snapshot contains 270 additions and three edits, totaling 4,455,449 raw bytes. The classification is 264 research-package files, three Lean modules and six policy/classification files. Of the research files, 86 are executable programs: 79 Python, four JavaScript modules, two shell scripts and one C++ source. The parent runner covers 54 Python programs. `programs.json`, `lean-census.json`, `checks.json` and `historical-local-source.json` retain the corresponding inventories and successful exact original source inspection.

All 273 current blobs and 29 additional historical versions were acquired and checked against their Git object identities. The external object directory enables historical reads without modifying the shared checkout or fetching the entire partial clone. The original source-policy implementation successfully authenticated the exact ten-commit lineage. Its 25 controls pass in both Python modes; the original payload inventory passes with 263 indexed files, plus its manifest.

## Concrete composition rule

Let `L` be the original research head, `R` the final qualified repaired333 parent, `J` the authored composition merge, `K` the source seal and `G` the generated-product successor.

Use the actual PR333 merge/main head for `R` when it passes the repaired source validator and has the qualified source tree. If that merge head differs from the qualified branch head, verify its tree, source receipt and final-main checks explicitly. Freeze `R`, its tree and its repaired policy digest only after that review.

`J` must have exactly the ordered parents `[L, R]`. Starting from the original PR340 branch preserves all ten research commits as its first-parent history. The second parent preserves the complete repaired333 history. The tree is constructed from all of `R`, every one of the original 270 research additions, exactly three computed collision resolutions, and the separately reviewed new support files. No old research source, repaired source, frozen fixture or canonical product is edited in `J`.

The three collisions are:

| Path | Exact resolution |
|---|---|
| `research/RHRC/graph/FILE_CLASSES.json` | Start with `R`; apply the original PR340 finite path classifications; prepend exact classifications for the new support and new policy. |
| `research/RHRC/graph/SEMANTIC_CLOSURE_CONFIG.json` | Start with `R`; add the original three PR340 standalone candidate roles and any explicitly reviewed new Lean roles. The current draft adds only `.lean.in` fixtures, so it adds no extra formal module role. |
| `research/RHRC/integration/documentation_combined/merge_all_scope.py` | Start with `R`; route a descendant of both exact parents to the new composition validator before the repaired333 route; reject an unreviewed composition marker. |

The reviewed ledger binds each collision's base, repaired, research and resulting Git object/mode. It binds every new support path and object, with a closed field set and exact classification. A research addition colliding with an existing repaired path rejects even when its blob happens to be equal. Deletions, additional parents, reordered parents, source-mode changes, unreviewed additions, parent-source changes and protected-product changes reject.

`K` is a separate successor that adds only `STEP4_RESEARCH_COMPOSITION_SCOPE.json` and replaces the new validator's zero policy digest with that policy's exact SHA-256. Subsequent descendants can change only the 61 permitted canonical products. All 77 active products remain tracked, including the 16 protected shards. The 221 protected historical source paths remain inherited. The resulting source receipt retains the original integrated schema and all nonacceptance fields, while adding a distinct composition epoch and exact two-parent identities. Generated freshness remains a separate requirement.

The external historical prototype authenticated both parents and successfully constructed all three postimages. It kept the 8,872 paths of historical `R`, added all 270 research paths, and admitted exactly 14 reviewed draft support files. Its outputs are in `prototype-ec86059a-postimages/`; the report explicitly disclaims final-parent and seal status.

## Installed preview layout

| Implementation | Repository location on the preview branch |
| --- | --- |
| Composition validator | `research/RHRC/integration/documentation_combined/step4_research_composition_scope.py` |
| Composition controls | `research/RHRC/integration/documentation_combined/test_step4_research_composition_scope.py` |
| Literal fixtures, catalog, adapters and research controls | `verification/step4-pr340/`, at the directory's top level |
| Dedicated research workflow | `.github/workflows/step4-pr340-research.yml` |
| Reusable native pair workflow | `.github/workflows/step4-pr340-native-pair.yml` |
| Eight inherited workflow copies | `.github/workflows/step4-pr340-inherited-*.yml`; render these again from final `R` before the authored composition |

`INSTALL_MANIFEST.json` records these 24 source files at their `target` paths.
Its `draft` fields retain the earlier external drafting names as provenance;
`qualification/` and `routing-prototypes/` are not installed directories under
`draft-record-20261214/`. This plan, the installation guide, manifests and other
review records are in `verification/step4-pr340/draft-record-20261214/`.
The external prototype script and historical audit inventories remain review
aids rather than automatic composition additions.

The reviewed source census must be computed again after filling final `R`
identities, rendering the inherited workflow copies from final `R`, and completing
review corrections. Installing the preview files has not configured those pins,
authorized production execution, or sealed a composition. The own-policy pin
remains zero in `J` until the separate seal successor is constructed.

## Three-module formal qualification

| Original module | Actual theorem namespace | Lines | Theorems |
|---|---|---:|---:|
| `Native/LocalScale.lean` | `Zeta23.Step4Compression.Native.LocalScale` | 184 | 13 |
| `Native/ReciprocalBlocks.lean` | `ReciprocalBlocks` | 323 | 19 |
| `Native/ScalarDual.lean` | `ScalarDual` | 297 | 17 |
| Total | | 804 | 49 |

All three modules import Mathlib and no arithmetic-project module. The literal expected-type proposals preserve the original hypotheses, quantifier order, implicit/explicit binders and Hilbert-space instances. They are separately retained source fixtures, not types regenerated during qualification. The unused `InnerProduct` notation scope was removed from all three proposals after review; no original Lean source was edited. Mathlib's pinned finite-sum syntax is globally declared, so no additional `BigOperators` scope is needed.

The current catalog SHA-256 is `2599ce8564a3713efc16a50b7337cb64e1610bbb0332eaebfb3c81678da8440f`. The [14 December fixture correction](FIXTURE_CORRECTION_20261214.md) restores the two Hilbert instances retained by `ScalarDual.full_residual`; the earlier reviewed expectation omitted them. The catalog pins all three original source blobs and SHA-256 values, all 49 theorem roots and literal expectations, and Lean `leanprover/lean4:v4.33.0-rc2` with Mathlib `51e6992efd06126df61a496bebf8f49482a4e129`. Every new row has a null original-unit identifier. The original 186-unit contract bytes are independently authenticated and remain unchanged.

The adapter reuses the inherited native execution machinery unchanged. Every execution authenticates the complete combined source policy and original frozen fixtures before staging. The direct/public import census is checked separately: LocalScale has four public plus one tactic import, ReciprocalBlocks three public plus four tactic imports, and ScalarDual four public plus two tactic imports. All are Mathlib modules. Stock runs compile fresh source objects, compare exact types and binder structure, report allowed axioms, export and validate the complete four-channel dependency closure, reject arithmetic-project origins and compiler-trust shortcuts, and authenticate the installed runtime and freshly rebuilt dependency packages. An additional research-only closure check admits only the selected module's own project declarations; the inherited native gate's broader allowance for other `Zeta23` modules is not needed here. Comparisons consume the actual retained logs, source bindings, raw objects, closure graphs and command receipts. Independent repeats use real boot/path provenance; a copied run does not satisfy the pair.

There are two required formal campaigns:

1. Three module stock pairs, one per module, each with two genuinely fresh dependency rebuilds. These establish stock/type/binder/axiom/closure/runtime evidence and explicitly retain a separate alternate obligation.
2. Ten alternate partition pairs: three LocalScale, four ReciprocalBlocks and three ScalarDual partitions. Each deterministic partition selects at most six original theorem rows. Each a/b job freshly repeats stock and closure, builds the pinned Lean4Lean checker and its pinned Batteries source, then runs the full independent kernel replay and invalid-export control. The original full gate remains required for every partition. The partition census covers all 49 original roots exactly once.

The final join requires all three stock receipts, all ten complete alternate pair receipts and all 19 finite-study receipts from one exact workflow run and attempt: 32 inputs. Missing partitions, extra files, earlier-attempt artifacts, incomplete jobs, partial replay modes, mismatched source/engine trees or acceptance promotion reject. A stock receipt cannot substitute for an alternate partition. Stock and alternate execution are separated so no job couples all 13, 19 or 17 theorem roots with independent kernel replay. Actual hosted durations remain to be measured; the <=6-root shape follows the repaired333 partition architecture.

## Finite research command inventory

Two distinct Encabulator revisions are required; substituting the later revision for early experiments is rejected.

| Experiments | Commit | Tree |
|---|---|---|
| Early and spectral | `e4eb516643ceeae2cd2cce9cced053bfd22baafe` | `82b02b7a02a34cd3ded96a115702ee5976056226` |
| Signed dual and descent | `bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884` | `0b908fb16f0fc7abf34a8dc4731be19ff569334c` |

The eight finite group jobs run `python3 -IB check.py --group GROUP` from `research/step4-local-20261212`. Their expected program counts are advances 23, sources 1, research 12, linkup 6, local 8, transfer 2, blocks 1 and origin 1. This is the exact 54-program parent census. The original runner regenerates its C++ window-bracket input and authenticates the resulting bytes before dependent replay.

The remaining eleven commands use the original scripts. Here `E` is the appropriate external engine checkout and `OUT` is a new external evidence directory.

| Working directory under payload | Original command | Engine |
|---|---|---|
| `encabulator` | `python3 -B filter/run.py E OUT/filter` | Early |
| `encabulator` | `python3 -IB weil/verify_stencil.py --repo E` | Early |
| `encabulator` | `node products/checks.mjs E` | Early |
| `encabulator` | `python3 -B ramp/checks.py --analysis E/companions/discovery/analysis` | Early |
| `spectral` | `python3 -B jet/replay.py E OUT/jet` | Early |
| `spectral` | `python3 -IB matrix/check_index.py --repo E` | Early |
| `spectral` | `node cayley/checks.mjs E` | Early |
| `spectral` | `python3 -B sign/checks.py --analysis E/companions/discovery/analysis` | Early |
| `spectral/jet` | `python3 -IB strict.py E OUT/strict` | Early |
| `dual` | `bash replay.sh E --full` | Later |
| `descent` | `bash replay.sh E --with-rust` | Later |

The hosted finite workflow uses Python 3.12, SymPy 1.14.0, mpmath 1.3.0, Node 24, a C++20 compiler and Rust 1.85.0 for the final descent job. Rust's dependencies are fetched with the original lockfile before its offline replay. The full signed-dual run must regenerate all ten contour samples; `--quick` is not accepted. The final descent job requires the Rust replay; `--portable` is not accepted as that hosted gate.

Each replay checks the original source inventory before and after execution, verifies a clean exact engine commit/tree, records the real command/cwd/exit/log digest, and verifies unchanged source afterwards. The aggregate reconstructs the exact allowed command and checks all three retained execution stages and their logs. The original dual/descent scripts remove their temporary proof directories, so their execution logs are retained; the original finite verifier code and inputs remain source authenticated.

The separate local campaign has already passed all 54 parent programs, all nine early/spectral commands, the full signed-dual replay and portable descent. It additionally regenerated and checked all 32 coupled descent goals under optimized Python. All 273 copied research files and both engine checkouts remained unchanged. That evidence is recorded in `/workspace/library-files/zeta23-repair-runtime-20261214/audit/pr340-replays/REPORT.md`. Native Rust was not available locally, so the complete hosted Rust gate remains outstanding. These results establish finite replay evidence, not the infinite claims of the papers.

## Acceptance sequence and current workflow gaps

The six successful workflows on the original research head cover older RHRC contact, source-inertia, signed-ray, interval and Step1–3 work. Their exact run identities are in `checks.json`; none references these three modules or the new research package qualification. They provide no fresh 49-root native qualification, complete new-package replay or combined canonical freshness evidence.

After selecting the final qualified `R`, run the new composition proposer against a separately reviewed finite support inventory. Create `J` with parents exactly `[L, R]` and the computed postimages, then run the seal command to obtain `K`. These CLI shapes are implemented by the draft:

```text
python3 -B -m research.RHRC.integration.documentation_combined.step4_research_composition_scope propose --repo REPO --reviewed REVIEW_JSON --out NEW_EXTERNAL_PROPOSAL
python3 -B -m research.RHRC.integration.documentation_combined.step4_research_composition_scope seal --repo REPO --reviewed REVIEW_JSON --authored J --out NEW_EXTERNAL_SEAL
```

Authenticate the clean sealed checkout with the existing source and classification commands:

```text
python3 -B -m research.RHRC.integration.documentation_combined.merge_all_scope --check
python3 -B -m research.RHRC.integration.documentation_combined.merge_all_scope --check-classification
```

Reuse the existing canonical producer and independent checker in separate clean checkouts of `K`. They already bind exact source, workflow run/attempt, products, patch and candidate tree. Set the same real workflow run/attempt context for all phases, build the existing extraction targets, then use:

```text
lake build Zeta23.RHRC.DeclarationDependencyExport Zeta23.RHRC.SourceCandidateResolution
python3 -B verification/step4-pr333/canonical_successor.py produce K PRODUCER_DIRECTORY
python3 -B verification/step4-pr333/canonical_successor.py independent K PRODUCER_DIRECTORY --checker CHECKER_RECEIPT
python3 -B verification/step4-pr333/canonical_successor.py publish-check K PRODUCER_DIRECTORY --checker CHECKER_RECEIPT
```

The materializer's direct modes are `--write` and `--check`. They must reach byte-current state under the existing dependency ordering. All generated changes must remain within the 61 permitted products; all 77 products and 16 protected shards are rechecked. Publish only the exact independently authenticated generated child `G`, preserving its parent.

Retarget PR340 to main after PR333 is merged. At the final combined candidate `G`, require the dedicated new research workflow and all applicable inherited original333 qualification. Generic workflow-dispatch tooling is unavailable in this session, so it is not the launch plan. Eight additive, exact-postimage execution copies supply the missing routes: integrated, full 59-scope supplemental, paper, shared, direct S3, alternate, canonical and 99-entry contract replay. They preserve original workflow bytes, proof commands, matrices and workers. A source-authorization prerequisite checks the complete current composition and reconstructs every copied workflow from authenticated `R` source. The only proof-routing substitution is the supplemental planner: it derives all 59 scopes and 174 roots from the unchanged checked registries, preserves the original full campaign marker, and records a distinct current-composition activation rather than claiming a fictitious previous PR head.

Seven copies run only for exact PR340/main/original-head-branch events or a push to `ops/step4-pr340-qualification`. The 99-entry contract replay copy is push-only on that staging ref because the untouched original contract workflow already runs on the final main-targeting PR head. Canonical, alternate and contract copies use separate concurrency keys while retaining original cancellation policies. The dedicated 49-root/19-study research workflow uses the same explicit staging route and exact PR340 guard. There is no push-to-main widening. Read `INSTALLATION_README.md` for the concrete GitHub-app ref-update sequence, final-parent re-rendering and current proof/artifact obligations.

The canonical relay can continue to publish the independently checked child to the initialized `ops/step4-generated-SHA` ref. Its workflow token push is not assumed to launch the next push campaign. Advance the dedicated qualification ref or the final PR head with the GitHub app using the expected old SHA, then verify every new run's exact `head_sha`. Do not reuse a predecessor's successful run as the new head's evidence. None of the copied execution routes replaces the original 186-unit contracts or historical source gates.

Any correction to source or fixtures after `J` invalidates that seal and requires a separately reviewed successor policy. Any new generated head requires exact-head qualification; a successful predecessor run is not final-head evidence. Merge by ordinary merge commit only after source, inherited333, new research and canonical obligations all pass on the final candidate. Verify the resulting main commit and its source/classification/generated state again.

Throughout this procedure, RH, C1 and the independent Step4 supplier remain OPEN. Universal M48 selected-index supply, S5/signed Möbius contraction and cofinal spectral upper bounds remain explicit scientific obligations. No receipt in this draft promotes a supplier or accepts a global proof.
