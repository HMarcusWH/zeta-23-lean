# Current source and verification state

## Checked results at a glance

**All seven RH endpoints passed Lean and Nanoda together on 29 December 2026 UTC.** [Run 52383057227](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52383057227) checked [`f2df1d93`](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81). Its [combined index](../verification/rh-six/archive/52383057227/index.json) records all twelve job receipts. [Verify the archive offline](../verification/rh-six/README.md#seven-route-evidence).

The original checks finished on 27 December 2026. [The native Step 4 check](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52055154725) added [`throughGeneratedPair`](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/Finish.lean) at `2a251714`. [Run 51996539046](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046) checked [six theorems without hypotheses](../PROOFS.md#six-checked-endpoints) at source [`c60de92b`](https://github.com/HMarcusWH/zeta-23-lean/tree/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad). Each concludes Mathlib’s `RiemannHypothesis` with only `propext`, `Classical.choice` and `Quot.sound`. The [archived index](../verification/rh-six/archive/51996539046/index.json) records **formal validation PASS** and **project admission PENDING**.

| Arithmetic input | Checked endpoints | Which deductions share an input? |
| --- | ---: | --- |
| [Alpöge–Claude compact arithmetic](../Zeta23Arithmetic/PORT_NOTICE.md) | 5 | Route I uses Perron transfer. The compact-window pair shares a window estimate, and Routes II and III share a second window estimate obtained by weighted rate transfer. |
| [OpenAI tensor arithmetic](../research/S5Transfer/README.md#provenance) | 2 | `tensor_rh` gives RH before S5. `throughGeneratedPair` obtains RH from C1 after the native suppliers have been checked. |

**Manual admission remains open for RH, C1 and Step 4.** The compiler results above answer a different question from the [independent review of the companion’s geometry](../papers/2026-12-04/master/Canonical_Weil_Independent_Review_2026-12-04.md). The [23 other named RH declarations](../PROOFS.md#research-variants) are cataloged separately.

The [combined replay](REPRODUCIBILITY.md#all-seven-on-main) checks all seven endpoints at one event commit. The historical records above retain their original source revisions. Cite a fresh run only after its complete summary succeeds.

## Independent Step 4 research

**OPEN.** The [new research direction](PROJECT_GUIDE.md#independent-native-step-4) asks for a signed arithmetic estimate that would supply S5 and C1 without the two existing arithmetic inputs. The finite checks concern the convolution identity and sign controls. The cofinal bound is unproved. The [source inventory](../verification/native-tensor-step4/README.md#source-provenance) also identifies inherited analytic dependencies in the checked seventh endpoint.

## Native tensor Step 4

The [native profile](../research/NativeTensorStep4/README.md) closes the exact order-one S5 conjunction and cofinal moment-slice C1 contract using OpenAI arithmetic. Neither supplier depends on RH or on the other supplier. The existing generated-pair consumer yields RH from C1.

* [S5 compilation](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52045763127) at `f4b50fea` built 1,391 modules without reuse. All 1,391 object hashes agree with the ordered run.
* [Ordered verification](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52055154725/job/160955133397) at `2a251714` reused 1,700 inherited records and compiled all five new proof modules. Lean default, Lean paranoid and Nanoda accepted the export of six supplier statements and one RH conclusion. The [archive](../verification/native-tensor-step4/README.md) includes the three dependency inventories and rejection controls.

These results apply to the isolated Lean 4.34.1 port. The separate printed Round 8 reconstruction, the analytic premise in `Expansion → Equation10` and the manual review remain outside this check.

## 27 December 2026 · Six-route verification

The [verification workflow](https://github.com/HMarcusWH/zeta-23-lean/blob/c0ce5052ef5ebfc37addd8861baa345b8ad8d19a/.github/workflows/rh-six-main.yml) ran at `c0ce5052` and checked out the proof sources at `c60de92b` separately. All 13 jobs passed, including the rejection tests and the [final summary](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160877138678).

* The first five routes used the Lean 4.35.0 stage with 22 recorded compatibility replacements. Each pair of independent builds produced the same SHA-256 digest for its endpoint’s `.olean` file.
* The [tensor job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673854) built 1,016 modules with Lean 4.34.1. The Lean 4.36.0 comparator checked the exports with Nanoda and both Lean kernels. That job stopped at `tensor_rh`. The downstream S5 results retain the separate evidence below.

Use the [archive guide](../verification/rh-six/README.md) to verify the receipts. A new source revision needs a fresh run. The [earlier checks](../verification/README.md#earlier-checks) remain useful for comparing dependencies. For example, [CircleMean](../Zeta23Arithmetic/Lib/DiscreteSeries/CuspKernel/CircleMean.lean) and [HolomorphicIntegral](../Zeta23Arithmetic/Lib/General/Analysis/HolomorphicIntegral.lean) differ from the 1 December versions.

## 26 December 2026 · Local S5 verification

**The two order-one supplier statements passed Lean without premises.** The [checked source](../research/S5Transfer/S5Transfer/Closed.lean) uses the locally included tensor argument to establish Mathlib’s `RiemannHypothesis` first. The displacement equivalence and the native rate theorem then yield `S5Abs 1` and `S5Contract 1 0`. This route is independent of the inherited arithmetic supplier. It does not derive RH from an independent estimate on S5.

| Question | Evidence |
| --- | --- |
| What compiled? | The [incremental Lean 4.34.1 build](../research/S5Transfer/verification/result.json) at `9b8e3bf5` covered 1,015 tensor modules, 375 Zeta23 modules and seven transfer modules. Recompiling the seven against the built dependencies reproduced identical objects and logs. |
| What remains in the moment argument? | The [last theorem](../research/S5Transfer/S5Transfer/Check.lean) proves `Expansion → Equation10`. The uniform contour estimate remains a paper step. Neither native supplier takes this premise. |
| What did the replay check? | [Nine regenerated evidence files](../research/S5Transfer/verification/finite.txt) matched byte for byte. They cover finite computations and graph checks. |
| What changed in the historical record? | The project’s manual admission status and the original Round 8 reconstruction remain separate. The [local build](../research/S5Transfer/README.md) follows the reproduction option in [Round 8, §8](../research/round8-native-20261214/specification/BUILD.md). |

## Referee edition

The **4 December 2026 referee edition** of *Canonical Weil Forms and Arithmetic Rate Transfer* includes the journal, companion, formal supplement and short account. [PR #338](https://github.com/HMarcusWH/zeta-23-lean/pull/338) merged the edition and the [40-paper editorial release](../papers/2026-12-04/README.md) on 5 December at [`1da0bcb3`](https://github.com/HMarcusWH/zeta-23-lean/tree/1da0bcb38aad454cb84682053bccc2118dcfe065). The [referee edition](../papers/2026-12-04/master/README.md) and its [statement map](../papers/2026-12-04/master/Canonical_Weil_Statement_Map_2026-12-04.csv) are the starting points for citations.

The [release documentation audit](DOCUMENTATION_AUDIT_2026-12-05.md) lists the reader-guide changes, gaps found at the publication merge and checks for the documentation update.

## Exact mathematical and evidence boundary

Before the six-route run, the project checked the endpoints at different revisions. The [strict compact/Perron check](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/45992350728) covered one endpoint. The [compact-window run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257894687) checked two further endpoints, one spectral and one by displacement. The [1 December run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) checked the two native endpoints in the referee edition. Each native aggregate recorded **formal validation PASS** and **project admission PENDING**. The [tensor check](../research/S5Transfer/verification/Check.txt) records the Lean axiom report for the sixth endpoint.

The [4 December correspondence report](../papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md) covers 68 numbered journal entries and 774 companion entries. The authors distinguish conventional reasoning from formal dependencies. Questions about the period and lattice normalizations, projected Selmer data and local exchange measures remain open for independent review. The [weighted benchmark D3](../Zeta23/RHReference/NativeWeightedDisplacementAdapter.lean) and the [generalized paper statements](master-paper-generalizations.md) have separate verification records.

### Integration checkpoints

| Checkpoint | Record |
| --- | --- |
| [#343](https://github.com/HMarcusWH/zeta-23-lean/pull/343), 26 December | [Proof catalog](../PROOFS.md) merged at [`c60de92b`](https://github.com/HMarcusWH/zeta-23-lean/tree/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad), the source revision of the [six-route run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046). |
| [#342](https://github.com/HMarcusWH/zeta-23-lean/pull/342), 26 December | [Order-one S5](../research/S5Transfer/README.md) on the [Round 8 base](../research/round8-native-20261214/README.md) at `cabedaba`. The [archived checks](../research/S5Transfer/verification/result.json) identify the exact proof revision. |
| 21 November | [Frozen research archive](RESEARCH_ARCHIVE_2026-11-21.md). |
| [#323](https://github.com/HMarcusWH/zeta-23-lean/pull/323), [#324](https://github.com/HMarcusWH/zeta-23-lean/pull/324), [#327](https://github.com/HMarcusWH/zeta-23-lean/pull/327) | Strict compact/Perron proof integration, infrastructure and compact-window repair. |
| [#330](https://github.com/HMarcusWH/zeta-23-lean/pull/330), 29 November UTC | Integrated four proof stacks at `a99ea70eecd9529dcede86d63689df701c938886`, tree `5d5e3ecec13569b5dd8c57375d5eabc1433fec4e`. |
| [#331](https://github.com/HMarcusWH/zeta-23-lean/pull/331), 29 November UTC | [Papers XXX–XXXV](../papers/2026-11-29/README.md) at archive commit `f06909c160f3b3ce823cbae57b4219ca0d0b5510`. The 30 November consolidation started from merge `24895bed922d8a24ed8937c1cac56547260d4ddf`, tree `8ede84c302a7e312f4dc4d6f4de965b57c5ed7e2`. |
| [#332](https://github.com/HMarcusWH/zeta-23-lean/pull/332), 1 December | Merged the maintenance and Round 7 work at `a8f2c5930e79a26657fffeabb6833f68ba0d917b`. The native endpoint evidence names the separate checked revision above. |

## Integration and maintenance evidence

The 5 December editorial merge extended the repository beyond the reviewed Round 7 V8 source inventory. The [documentation workflow on the publication PR](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/47438778099) failed. Checking the published merge with the V8 validator reports `MSM V8 current inventory differs`. The [reproduction guide](REPRODUCIBILITY.md#december-publication-and-source-checks) gives the source-scope and graph checks for the December documentation revision. Their receipts apply to the revision checked.

The [PR #342 documentation run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51967556979) passed on the source that added the local tensor build. The following diagnostics belong to the November integration.

The #330 head `f2574209fa11244577a78c2c712997f84dd99a2d` had identical tree
to the GitHub test merge and the actual #330 merge. The
[main Lean job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46304731163/job/141477450206)
completed 9,113 build jobs, proof-escape scans of 166 and 683 files and the
scoped axiom audits. The compiler extractor reported 22,198 declarations,
1,280,018 dependency edges and 339 registered roots. These counts describe
that run, not an expanded terminal-proof qualification.

The [canonical producer](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46304731182/job/141490073160)
built 9,459 jobs, regenerated and checked the candidate products, then correctly
failed the committed freshness assertion. Nine derived files required refresh;
the separate RHKG check found four of those nine. The #331 archive subsequently
changed the source inventory again. The old artifact must not be applied as if
it described this new tree.

The #328 [diagnostic](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46194999629)
had weighted/terminal compiler failures at `bc227ee2`. The repaired source
blobs are retained in #330, but passing a later main build is not a new
dedicated weighted/terminal qualification. Historical replays (including
post-202 falsification and the bounded K3 boxes) keep their scientific
dispositions. Do not promote a green replay to theorem authority.

## Reproduction and publication

For the released PDFs, edition-specific checksums and source instructions, use the [latest-edition index](../papers/README.md#latest-editions) and [referee edition](../papers/2026-12-04/master/README.md). For all seven endpoints, start with the [proof catalog](../PROOFS.md). For the native endpoints as cited in the referee edition, use the [1 December workflow](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) and [record of its staged sources](../papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md). The [reproduction guide](REPRODUCIBILITY.md) and [authority guide](../research/RHRC/DOCUMENTATION_AUTHORITY.md) identify the controls for the relevant source checkpoint.

The dated November 21 orientation below is retained as historical material.
Its use of “current,” its incomplete-route assessment and its counts apply to
that snapshot. Historical renderer blocks and original receipts are not rewritten.

---

# Frozen research orientation — 21 November 2026

This page describes the mathematical source and research record preserved at
[archive commit `7597acdba0c7d0a81b8c3a5f229598e3f9b74ac9`](https://github.com/HMarcusWH/zeta-23-lean/tree/7597acdba0c7d0a81b8c3a5f229598e3f9b74ac9).
Later documentation changes explain that snapshot. They do not retroactively
change the source to which earlier proof or experimental receipts apply.

**This repository's RH attempt remains incomplete.** Its independent Step 4
arithmetic estimates are open. This is a statement about the archived programme,
not an undated assessment of external RH research.

Start with the [README](../README.md), [project guide](PROJECT_GUIDE.md),
[reusable components](REUSABLE_COMPONENTS.md), [results and formalization](RESULTS_AND_FORMALIZATION.md)
or [reproduction recipes](REPRODUCIBILITY.md).

## Source identity and evidence identity

| Object | Identity and interpretation |
| --- | --- |
| Research and manuscript archive | Commit `7597acdba0c7d0a81b8c3a5f229598e3f9b74ac9`, tree `9248b76d7aff60aab3bb775c4be9750dc6006003` |
| Named archive branch | `archive/2026-11-21-research-freeze`; use the commit above for an immutable citation |
| Written manuscript inventory | [43 original PDFs](../papers/README.md#all-pdfs-in-this-snapshot) and their [byte/blob manifest](../papers/MANIFEST_2026-11-21.json); two older PDFs remain elsewhere in the source |
| Current documentation | Read at the current checkout/PR commit; it is an explanation of the archive, not a new mathematical theorem checkpoint |
| Formal evidence | Declaration- and package-specific compiler, axiom and independent-consumer records; consult the [result map](RESULTS_AND_FORMALIZATION.md) and original receipts |
| Numerical and paper evidence | Individual finite ranges, methods, source pins and derivation status remain attached to each record |
| Source-policy and generated-state checks | Follow the [current authority guide](../research/RHRC/DOCUMENTATION_AUTHORITY.md); accepting the file inventory does not establish a mathematical claim |

The archive commit added manuscripts and documentation. It did not perform a
new whole-repository Lean build or independent mathematical review. A package's
old green receipt must be matched to its checked source; the later presence of
that package in a merge does not create a new receipt.

## What the final source includes

| Layer | Contents | Inspect |
| --- | --- | --- |
| Upstream Zeta23 | Zero-proportion results and analytic/linear algebra foundations with their own comparator statements | [Upstream guide](../UPSTREAM_README.md), [audit](../UPSTREAM_AUDIT.md) |
| Finite Weil / CCM and exceptional-zero programme | Exact canonical forms, boundary-flat detectors, parity and contact geometry, and the complete Step 1–3 packet | [Project guide](PROJECT_GUIDE.md), [complete output](../Zeta23/ExceptionalZero/Step123CompleteOutput.lean) |
| OPICA, follow-up and Rounds 2–4 | Obstruction transport, native fields/window rates, causal/Gram certificates, simultaneous parity negativity, source/spectral budgets and conditional closure consumers | [Integration map](../research/RHRC/integration/README.md) |
| November arithmetic frontier | Moment-slice carriers, finite certificate soundness, zero-strip rate ladder and RH-equivalent lower-bound contracts | [Frontier guide](../research/RHRC/integration/opica_round4/arithmetic_frontier/README.md), [12 November handover](../research/RHRC/integration/opica_round4/arithmetic_frontier/HANDOVER_2026-11-12.md), [ZeroFreeFloor.lean](../Zeta23/OPICARound4/ArithmeticFrontier/ZeroFreeFloor.lean) |
| Round 5 parity bridge | Exact moment shift, range/kernel relation, dimensions and parity-seed short exact sequence | [ParityMomentBridge.lean](../Zeta23/OPICARound5/ParityMomentBridge.lean) |
| Round 6 finite arithmetic | Native cells and shell geometry, signed costs, survivor/partner accounting, parity-deficit products and stopping trees | [Round 6 guide](../research/RHRC/integration/opica_round6/README.md), [finite typed audit](../Zeta23/OPICARound6/PrimeFactorPaths/Verify.lean) |
| Supporting research system | Bounded composition, independent evidence checking, framework adapters, compiler dependency graph and arithmetic constraint graph | [Framework guide](FRAMEWORKS.md), [repository map](REPOSITORY_MAP.md) |

The arithmetic-frontier handover includes increments 6A and 6B. Its original
“current-head CI pending” language is historical evidence wording, not a live
status for this documentation branch. The original native follow-up also keeps
its separate [100-root/28-unit ledger](../research/RHRC/integration/opica_followup/continuation/2026-10-22/ROOT_LEDGER_100.json).
Later package completion does not silently complete that older acceptance scope.

## Where the mathematics stopped

The project has several alternative sufficient routes. The final source does
not require every route to succeed, and a new coordinate description is not a
new independent arithmetic input.

| Route family | Available mechanism | Missing input or boundary |
| --- | --- | --- |
| Ground/resolvent and joint-index routes | Conditional consumers, actual source identities and physical parity/ground adapters | Independent source comparisons, relevant shared-ground or singular cases, or the stated joint-index bound; read the [closure register](../research/RHRC/integration/opica_round4/CLOSURE_OBLIGATIONS.json) in its exact scope |
| Causal approximation and signed observation | Exact range/residual and quiet-observation implications | A source-specific zero residual limit or sufficiently small complete signed observation with all costs retained; see [NativeCuts.lean](../Zeta23/OPICARound2/NativeCuts.lean) |
| Moment-slice bounds | RH equivalences for cofinal, semibounded, polynomial and subexponential contracts, plus a zero-strip rate ladder | Proof of the required arithmetic bound; proving equivalence does not establish it |
| Round 6 survivor/parity-product routes | Finite algebra, native-cell transfers and paper reductions to signed arithmetic targets | The independent growing-horizon upper and formal validation of the complete paper transfer remain separate obligations |

For Round 6, [the route guide](../research/RHRC/integration/opica_round6/README.md)
explains `ACTUAL_UPPER`, `P303_OPPOSED_PRODUCT_UPPER`,
`N20_JOINT_ARITHMETIC_UPPER` and `PAPER_ROUTE_VALIDATION`.
The [constraint register](../research/RHRC/integration/opica_round6/CONSTRAINTS.json)
keeps source records, joint premises, alternative routes and context edges
separate. Finite stopping or cancellation identities do not supply the
asymptotic signed estimate.

Later manuscripts may strengthen a selected packet or remove an obstacle on a
specified subroute. Read the [result-level supersession map](RESULTS_AND_FORMALIZATION.md)
before treating an older open statement as the final formulation. Those scoped
improvements do not establish the independent Step 4 estimate.

## How to use this snapshot

To understand the attempt, follow the [four-step guide](PROJECT_GUIDE.md). To
reuse a result, choose a [component](REUSABLE_COMPONENTS.md), inspect its exact
assumptions and imports, and follow its [example](EXAMPLES.md). To reproduce
formal or finite evidence, select a [recipe](REPRODUCIBILITY.md) with the intended
scope. The default build is the inherited root, not an audit of every research
file.

The [archive overview](RESEARCH_ARCHIVE_2026-11-21.md) describes the manuscripts
and provenance. Research freeze and GitHub's administrative read-only archive
setting are separate; this page records the former and does not assert the
latter.

## Earlier orientation, preserved as history

The complete earlier page follows unchanged. Its active-PR directions, counts,
“current” headings and pending gates belong to the dated checkpoints stated
there; use the November 21 sections above for repository-wide orientation.

<details>
<summary>30 October snapshot with 2 and 7 November overlays</summary>

# Dated source and navigation snapshot — 30 October 2026

**Arithmetic frontier — 7 November 2026:** Increment 1 on PR #299 adds exact moment-slice carriers, conditional (C1) and selected-packet consumers and finite certificate consumers; see the [build specification](../research/RHRC/integration/opica_round4/arithmetic_frontier/BUILD_SPEC.md). RH and Step 4 remain OPEN.

**Superseding research handover — 2 November 2026:** current work is [PR #299, Madness?](https://github.com/HMarcusWH/zeta-23-lean/pull/299). See the [published handover](../research/RHRC/integration/opica_round4/progress/2026-11-02/HANDOVER.md). The 30 October snapshot below is preserved as history.


This page is the repository-wide orientation snapshot for the Round 4 branch.
It is **not a live CI receipt**. Use [PR #298](https://github.com/HMarcusWH/zeta-23-lean/pull/298)
for the current head, workflow attempts and review state. Return to the
[README](../README.md), [project guide](PROJECT_GUIDE.md),
[repository map](REPOSITORY_MAP.md) or [framework guide](FRAMEWORKS.md).

## Source scope

| Object | Recorded checkpoint |
| --- | --- |
| Accepted Round 3 parent | PR #297, commit `fe16565b2a31fb8b68bef916ae8f04d535880e7a`, tree `5442650eb749576e4a82e2d57460a4b97e19b5a9`. |
| Active development | Round 4 in PR #298, branch `research/opica-round4`; leave merging to the maintainer. |
| Research integration checkpoint | `4e16b9b85abe5a62618e04fab7de50ac9ec832ae`. |
| Subsequent CI portability repair | `bd95b5b5c2448c4da042702adcb6ba221c03415a`, tree `08589b17ae5e6d8ed607d0f5f4b2d02c9fa78340`. |
| This documentation revision | A descendant of that repair; obtain its exact hash from Git or the PR. It does not claim a future commit has passed CI. |

The [build manifest](../research/RHRC/integration/opica_round4/BUILD_MANIFEST.json)
closes the reviewed delta against the accepted parent. Old registries,
mathematical sources and compiler pins retain their original authority scope.
The frozen Control-v2 PR #287 blocks on older pages are preserved historical
records; they do not route the active Round 4 branch.

## What Round 4 currently contains

- Governed, bounded composition with independently reconstructed target types,
  full kernel/axiom checking, source-bound journals and eleven acceptance lanes.
- A support inventory extending the retained **397 named declarations in 40
  owned Lean modules**, including the original 98-declaration subset. Eight
  [source-constraint and error-reduction modules](../research/RHRC/integration/opica_round4/SOURCE_CONSTRAINTS.md)
  extend that scope; `ROOTS.json` records the exact current total. These are
  supporting results and conditional consumers, not a count of independent
  arithmetic restrictions or RH proofs.
- Three non-calibration composition targets: eventual closure, the actual
  signed source budget and the physical joint negative index. Their complete
  answer wrappers are withheld from the approved search menu.
- Six finite arithmetic probes with independent higher-precision reconstruction;
  these do not cover every aperture, cutoff or source configuration.
- Exact regular-cell, singular/shared-ground and source-arithmetic obligations
  retained as OPEN in the [closure register](../research/RHRC/integration/opica_round4/CLOSURE_OBLIGATIONS.json).

Read the [integration handover](../research/RHRC/integration/opica_round4/INTEGRATION_HANDOVER.md),
[math contracts](../research/RHRC/integration/opica_round4/MATH_CONTRACTS.json),
[support register](../research/RHRC/integration/opica_round4/ROOTS.json) and
[countermodel register](../research/RHRC/integration/opica_round4/COUNTERMODEL_REGISTER.json)
for the precise scope. Definitions of closing propositions prove that they are
well formed; they do not establish their independent premises.

## Validation boundary

At repair checkpoint `bd95b5b5`, local portable checks passed **156 tests in each
Python mode**, and numerical checks passed **23 tests in each mode**. The repair
[investigation](../research/RHRC/integration/opica_round4/CI_REPAIR_2026-10-28.md)
records the three confirmed prior-head failures and their regression coverage.
This navigation revision adds a closed documentation-migration regression;
the current [test inventory](../research/RHRC/integration/opica_composition/EXPECTED_TESTS.json)
is authoritative for its exact method count.

Local native checks establish only their recorded development scope.
Historical-native replay of canonical products is a structural/render check,
not fresh production qualification. Linux production isolation, all eleven
required lanes, their independent aggregate and exact-source compatibility
must pass on the actual pushed head. Inspect failed steps even when their
overall workflow is still running. Missing/skipped/stale evidence never passes.

## What remains mathematically open

RH, Step 4 and the independent source restrictions are **OPEN**. In particular,
the regular-cell chain still needs source-specific nonidentity/zero avoidance,
large-aperture separation and compatible interval selection; singular and
shared-negative-ground alternatives must be handled. The joint moving-test
arithmetic error budget is not proved. Causal approximation, complete signed
observation and the direct detector complement remain independent alternatives.

The original follow-up's [100-root ledger](../research/RHRC/integration/opica_followup/continuation/2026-10-22/ROOT_LEDGER_100.json)
has its own historical/narrow/full-release distinctions. Neither later package
numbers nor merging a PR silently discharge those original obligations.

## Updating this page

Date changes, cite exact source checkpoints, and distinguish checked receipts
from pending obligations. Do not copy live CI status into an undated claim.
Refresh this human navigation alongside package handovers; retain frozen
machine blocks and historical records. The
[documentation authority policy](../research/RHRC/DOCUMENTATION_AUTHORITY.md)
explains the precedence rules.

</details>

## Unified discovery successor (Round 7)

[Round 7 implementation](../research/RHRC/integration/opica_round7_unified_compression/README.md) extends the discovery system to the attributed arithmetic and native proof graphs. It preserves historical compiler epochs and the original 77-product contract. This source implementation is not a completed campaign or new theorem receipt. Launch is an explicit exact-head action after native preflight; release and RH admission remain separate.
