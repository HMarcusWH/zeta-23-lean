# Zeta23 / RHRC

## Order-one S5 · 26 December 2026

Lean checked **`S5Abs 1` and `S5Contract 1 0` without hypotheses** in the [local S5 build](research/S5Transfer/README.md). The proof uses OpenAI’s tensor arithmetic, included here, to establish Mathlib’s `RiemannHypothesis`. Zeta23 then gives zero displacement and both S5 bounds. This route avoids the inherited Alpöge–Claude arithmetic. Using these bounds to infer RH again would be circular.

The separate final-moment estimate, equation (10), still needs the uniform expansion in equation (6) in Lean. Manual admission of RH, C1 and Step 4 remains open. See the [theorem map](docs/RESULTS_AND_FORMALIZATION.md#order-one-s5), [compiler results](research/S5Transfer/verification/result.json) and [offline instructions](docs/REPRODUCIBILITY.md#offline-s5-build).

## Referee edition and formal verification

The 4 December 2026 referee edition of *Canonical Weil Forms and Arithmetic Rate Transfer* presents spectral and displacement deductions from a common fixed-modulus arithmetic estimate. The [journal, companion, formal supplement and five-page overview](papers/2026-12-04/master/README.md) are available together. The [40-paper editorial release](papers/2026-12-04/README.md) records the earlier papers and their corrections. The master volumes and the 40-paper release entered `main` on [5 December](https://github.com/HMarcusWH/zeta-23-lean/pull/338). The [latest-edition index](papers/README.md#latest-editions) covers all 52 research manuscripts, comprising 17 foundational tools and Papers I–XXXV.

On 1 December, stock Lean and Nanoda accepted both native endpoint declarations of Mathlib’s `RiemannHypothesis` on the verification stage for commit `4af99494`. The workflow recorded **formal validation PASS** and **project admission PENDING**. Independent mathematical review of the companion’s geometric argument remains open. The correspondence report identifies the use of Lean or conventional reasoning for all 842 numbered entries in the journal and companion. [Verification run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) · [Correspondence report](papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md) · [Publication readiness](papers/2026-12-04/master/Publication_Readiness.md)

## Integrated terminal routes

| Route | Source | Arithmetic handoff and evidence |
| --- | --- | --- |
| I — compact/Perron | [CompactEnergyAdapter](https://github.com/HMarcusWH/zeta-23-lean/blob/75c200a9c90f96c5b67e468afd1d8a3afeda4188/Zeta23/RHReference/CompactEnergyAdapter.lean) | Fixed-strip estimate and Perron transfer to the spectral contradiction. [27 November Lean and Nanoda checks](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/45992350728) at `75c200a9`. |
| II — native spectral | [NativeDirectWindowAdapter](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/Zeta23/RHReference/NativeDirectWindowAdapter.lean) | Complete literal windows feed C1 and the generated even/odd pair. [1 December checks](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) at `4af99494`. |
| III — native displacement | [NativeDirectDisplacementAdapter](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/Zeta23/RHReference/NativeDirectDisplacementAdapter.lean) | The same windows bound energy growth from zero displacement. [1 December checks](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) at `4af99494`. |
| Local tensor transfer | [Tensor comparison](research/S5Transfer/S5Transfer/Tensor.lean) and [native suppliers](research/S5Transfer/S5Transfer/Closed.lean) | The tensor route reaches RH before applying the native S5 rate theorem. [Lean 4.34.1 checks](research/S5Transfer/verification/Check.txt) at `9b8e3bf5`. |
| D3 — weighted benchmark | [NativeWeightedDisplacementAdapter](Zeta23/RHReference/NativeWeightedDisplacementAdapter.lean) | Separate weighted-energy comparison. The December terminal receipts cover II and III. |

Routes II and III share [the window supplier](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/Zeta23/RHReference/NativeDirect/WindowSupply.lean) and credited arithmetic inputs. The earlier TopG/VWin candidates have separate [direct-window](docs/direct-arithmetic-window.md) and [direct-displacement](docs/direct-displacement.md) verification profiles. Papers XXXIV and XXXV develop general moment and window results. [29 November manuscripts](papers/2026-11-29/README.md) · [Generalized statement map](docs/master-paper-generalizations.md)

## Choose a reading route

| I want to… | Start here | Continue with |
| --- | --- | --- |
| Reproduce the local S5 result | [Offline build](research/S5Transfer/README.md#run-offline) | [Exact statements](research/S5Transfer/S5Transfer/Check.lean), [finite replay](research/S5Transfer/verification/finite.txt) |
| Inspect the two journal deductions | [Referee edition](papers/2026-12-04/master/README.md) | [842-entry statement map](papers/2026-12-04/master/Canonical_Weil_Statement_Map_2026-12-04.csv), [formal sources and receipts](#integrated-terminal-routes) |
| Understand what the RH attempt built | [Project guide](docs/PROJECT_GUIDE.md) | [Mathematical glossary](docs/MATHEMATICAL_GLOSSARY.md), [paper/result map](docs/RESULTS_AND_FORMALIZATION.md) |
| Inspect the consolidated source and historical checkpoints | [Current state](docs/CURRENT_STATE.md) | [Round 6 finite arithmetic](research/RHRC/integration/opica_round6/README.md), [earlier closure alternatives](research/RHRC/integration/opica_round4/CLOSURE_OBLIGATIONS.json) |
| Reuse a theorem or technique | [Reusable components](docs/REUSABLE_COMPONENTS.md) | [Worked examples](docs/EXAMPLES.md), [reproduction recipes](docs/REPRODUCIBILITY.md) |
| Inspect the Lean source and checks | [Repository map](docs/REPOSITORY_MAP.md) | [Results and formalization](docs/RESULTS_AND_FORMALIZATION.md), [reproducibility](docs/REPRODUCIBILITY.md) |
| Understand or adapt the research tooling | [Framework guide](docs/FRAMEWORKS.md) | [Governed runner](research/RHRC/integration/opica_composition/README.md), [graph guide](research/RHRC/graph/README.md) |
| Learn from failed approaches | [Failure lessons](docs/PROJECT_GUIDE.md#what-failed-and-what-would-justify-reopening-it) | [Countermodels](research/RHRC/countermodels/README.md), [dead-route records](research/RHRC/DEAD_ROUTES.md) |

Contributors and AI agents should read [AGENTS.md](AGENTS.md) and the
[agent guide](docs/AGENT_GUIDE.md) before changing source or claims.

## What is in the repository

The project builds on [Anthropic's Zeta23](https://github.com/anthropics/zeta-23-lean),
which formalizes *More than two thirds of the zeros of the Riemann zeta function
are simple and on the critical line*. That upstream theorem has a different
scope from the fork's RH programme. The [upstream README](UPSTREAM_README.md),
[formalization metadata](formalization.yaml), [upstream audit](UPSTREAM_AUDIT.md), [LICENSE](LICENSE) and [NOTICE](NOTICE)
preserve its statements, provenance and attribution.

| Part | What was built | Entry point |
| --- | --- | --- |
| Upstream analytic and linear algebra foundations | Zeta and Dirichlet zero-proportion results, explicit-formula inputs, Hermitian linear algebra and independent comparator statements | [Upstream account](UPSTREAM_README.md), [comparator](comparator/README.md) |
| Finite Weil / CCM mathematics | Canonical finite forms, normalization, boundary-flat carriers, parity maps, Schur/contact calculus and source identities | [Project guide](docs/PROJECT_GUIDE.md), [CCM source](Zeta23/CCM) |
| Exceptional-zero and Step 1–3 construction | A hypothetical actual off-line zero produces a packet retaining its detector, finite image, source and quantitative consequences | [Complete output](Zeta23/ExceptionalZero/Step123CompleteOutput.lean), [typed consumer](Zeta23/RHRC/Step123CompleteOutputConsumer.lean) |
| OPICA and native follow-up | Obstruction transport, source transforms, window rates, Fourier/co-Poisson results, observations and their costs | [Original OPICA](research/RHRC/integration/opica/README.md), [follow-up](research/RHRC/integration/opica_followup/README.md) |
| Rounds 2–4 | Causal Gram/filter certificates, common-aperture parity negativity, newborn witnesses, signed spectral/source budgets and conditional closure consumers | [Package index](research/RHRC/integration/README.md), [Round 4](research/RHRC/integration/opica_round4/README.md) |
| Arithmetic frontier and Round 5 | Moment-slice bounds, zero-strip rate equivalences, exact finite certificates and a parity-moment exact sequence | [Frontier guide](research/RHRC/integration/opica_round4/arithmetic_frontier/README.md), [parity bridge](Zeta23/OPICARound5/ParityMomentBridge.lean) |
| Round 6 finite arithmetic | Native signed cells, prime-factor paths, survivor and partner accounting, parity-deficit products and finite stopping trees | [Round 6 guide](research/RHRC/integration/opica_round6/README.md), [finite source](Zeta23/OPICARound6/PrimeFactorPaths) |
| Round 7 proof-chain research | Compression targets, independent consumers and bounded searches | [Round 7 research profile](research/RHRC/integration/opica_round7_unified_compression/README.md), [minimum sufficient mathematics](research/RHRC/integration/opica_round7_minimum_sufficient/README.md) |
| Research infrastructure | Source-bound evidence, bounded proof composition, independent consumers, finite-menu selection and dependency/constraint graphs | [Framework guide](docs/FRAMEWORKS.md), [repository map](docs/REPOSITORY_MAP.md) |

Package numbers are development layers. They are not the four mathematical
steps, percentages of a proof, or interchangeable verification scopes.

## The proof route

RH says that every nontrivial zeta zero has real part `1/2`. This programme starts
with a hypothetical actual zero away from that line and tracks what it forces.

| Step | Mathematical role | Boundary |
| --- | --- | --- |
| **1. Fingerprint** | Produce a sign-sensitive obstruction while retaining source and multiplicity. | Detection does not exclude the zero. |
| **2. No-hide** | Show that suitable canonical finite detectors must reveal the obstruction. | Existence of a negative witness does not establish positivity of all detectors. |
| **3. Synchronized tracking** | Carry the same source lineage through finite, spectral, Fourier, arithmetic and causal descriptions. | An exact identity or transport does not supply an independent upper bound. |
| **4. Contradiction** | In the referee edition the shared arithmetic estimate bounds the full prime-power windows. Route II uses the even/odd spectral contradiction. Route III compares the bound with the growth forced by positive zero displacement. | Both deductions use the same arithmetic input. |

The compact/Perron route (I) uses [`principal_fixed_strip`](Zeta23Arithmetic/NativePrincipal.lean)
at one threshold. The fully quantified arithmetic theorem is equivalent to RH.
The [arithmetic port notice](Zeta23Arithmetic/PORT_NOTICE.md) credits the
upstream work of Levent Alpöge with Claude and Anthropic.

The [project guide](docs/PROJECT_GUIDE.md) develops the native argument, including a
same-aperture, same-cutoff even/odd ground example. Its four modern Paths A–D
cover complete signed observation, causal approximation, detector/contact energy
and pole-neutral parity geometry. The final November work makes several signed
arithmetic targets and their quantifiers more explicit. It also distinguishes
finite Lean transfer results from growing-horizon arguments that remain at
paper level.

## Using results outside this attempt

Start with the [component catalogue](docs/REUSABLE_COMPONENTS.md), which separates
abstract statements, source-specific constructions and research infrastructure.
Promising entry points include finite Gram witnesses, Schur derivative and
kernel-safe completion formulas, analytic-jet identities, exact-data positivity
certificates, weighted finite identities and stopping-cover duality.

Mathematical portability and software packaging are separate. Some modules have
small Mathlib-only import surfaces; a generic statement elsewhere may import a
large part of the zeta development. A new application must retain the theorem's
hypotheses or prove the adapter that changes them. The
[examples](docs/EXAMPLES.md) and [reproduction guide](docs/REPRODUCIBILITY.md)
show how to inspect that boundary.

## Read a claim with its evidence

| Description | What to inspect |
| --- | --- |
| Formal theorem, conditional implication or equivalence | Exact Lean declaration, all hypotheses, source pin, consumer and axiom/compiler receipt |
| Paper theorem or composition | Manuscript version, proof location and correspondence to formal ingredients |
| Finite certificate | Complete input domain, arithmetic method and independent reconstruction |
| Numerical or search observation | Tested range, uncertainty, configuration and scientific disposition |
| Counterexample or negative control | The precise inference refuted and the assumptions retained |
| Open target | The missing proposition and its quantifiers |

The [result map](docs/RESULTS_AND_FORMALIZATION.md) records these distinctions at
result level. A `FINAL` or `PROOFREAD` filename is not a referee report. A green
historical replay retains its historical scope, and a graph contact is not a
mathematical implication. The [authority policy](research/RHRC/DOCUMENTATION_AUTHORITY.md)
explains how source, contracts, evidence and narrative relate.

## Build, reproduce and cite

The [native verification workflow](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/.github/workflows/native-three-proof-review.yml) specifies the source staging and checks for II and III. For I, use the
[pinned compact/Perron instructions](https://github.com/HMarcusWH/zeta-23-lean/blob/75c200a9c90f96c5b67e468afd1d8a3afeda4188/verification/opica-strict-step4/README.md#reproduction).
They reconstruct the checked Lean 4.35.0 and Mathlib source tree.

The default `lake build` follows the inherited [Zeta23 root](Zeta23.lean); it does
not compile every research module in the repository. Use the
[reproducibility recipes](docs/REPRODUCIBILITY.md) for a named theorem, package,
finite replay or full governed acceptance. Compiler/package pins live in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).
Historical replay, source-inventory checks and fresh proof checks have distinct
roles.

For an individual manuscript, find its title and latest dated file in the [paper index](papers/README.md#latest-editions). The [referee volume manifest](papers/2026-12-04/master/MANIFEST.json) identifies the four PDFs, and the [40-paper manifest](papers/2026-12-04/MANIFEST.json) pairs the original and editorial hashes. For an individual paper, cite the author, title, printed version and dated file. For a master volume, include the volume and statement or page. For a formal result, give its declaration, checked source revision and run. [Citation examples](docs/REPRODUCIBILITY.md#citation). [Repository citation](CITATION.cff) · [21 November archive overview](docs/RESEARCH_ARCHIVE_2026-11-21.md)

## Historical records

The [November 21 research snapshot](https://github.com/HMarcusWH/zeta-23-lean/tree/7597acdba0c7d0a81b8c3a5f229598e3f9b74ac9) records how the
programme stood at archive commit `7597acd`. The
[original manuscripts](papers/README.md#all-pdfs-in-this-snapshot) preserve the written research.

[FORK_NOTES.md](FORK_NOTES.md), [AUDIT.md](AUDIT.md), dated handovers and old
research deltas preserve how the programme developed. Their former “current”
labels describe those checkpoints. The preserved block below is a historical
Control-v2 receipt; the [21 November overview](docs/RESEARCH_ARCHIVE_2026-11-21.md) is the
human entry point for this archive.

<details>
<summary>Historical Control-v2 snapshot: frozen PR #287 scope</summary>

This preserved machine block is a historical receipt, not current PR routing.

<!-- RHRC_CURRENT_STATE_BEGIN -->
## Current RHRC state

THEOREM AUTHORITY
- merged theorem authority = PR #287
- validated final head = 40495f39b7510b49a7fe3493b42d9fe3880d6d22
- merge commit = ecc6450f28eb6aed944bda8fe9a09296d033fc3e
- tree = a105ffd52c96cd0c39712dcdba45e967282efc9d
- status = MERGED_GREEN_THEOREM_STATE
- PR #275 full-space small-aperture coercive base = PROVED
- PR #276 exact legal successor ground >= 1 on 0 < L <= 1/512 = PROVED
- fixed-N production continuity = PROVED_MERGED_PR_278
- same-N off-line-zero contact = PROVED_MERGED_PR_278
- PR #284 compressed contact calculus = PROVED_MERGED_PR_284_C2_AND_INHERITED_FIRST_VARIATION; F04_PAIR_BALANCE_AND_FRONTIER_PROMOTED_AFTER_MERGED_PR_287
- PR #285 post-284 source-inertia package = PROVED_MERGED_PR_285
- PR #287 post-285 M70-M77 build = PROVED_MERGED_PR_287
- PR #272 CofinalCanonicalArithmeticCertificates <-> Mathlib RiemannHypothesis = PROVED / AUDIT-ONLY
- RH = OPEN

CURRENT RESEARCH FRONTIER
- current candidate PR = #NONE / NO_OPEN_CANDIDATE_PR
- candidate theorem-validation head = NONE
- candidate theorem-validation status = NONE
- merged experimental research evidence = PR #273 / CERTIFIED_CURRENT_PRIME_GROUND_RESPONSE
- fixed-N sign opposition = PROVED_MERGED_PR_277
- global ground propagation strength = RH_SUFFICIENT_AUDIT_PROVED_PR_277
- uniform domination strength = RH_SUFFICIENT_AUDIT_PROVED_PR_277
- active obstruction = OBS-060_GROUND_SPECTRUM_FIRST_CROSSING_BARRIER
- active subobligation = OBS-060O_CONTACT_CONDITIONED_PRODUCTION_SATURATION_EXCLUSION
- F04 production derivative authority = PROVED_MERGED_PR_287
- M74 canonical secular instantiation = PROVED_MERGED_PR_287
- next research target = POST285_CANONICAL_SECULAR_RAY_PRIME_FREE_F04_AND_FULL_ARITHMETIC_SOURCE_INEQUALITY
- required new information = INDEPENDENT_FULL_ARITHMETIC_SOURCE_RESTRICTION_ON_THE_RESOLVENT_SELECTED_CONTACT_RAY
- RH-sufficient terminal formulations are not counted as independent sub-RH progress

FRAMEWORK / GRAPH STATE
- PR #270 = FFBBP 1.7 / OoL-MVS 2.7.7 framework architecture authority
- post-#276 exactified source-only theorem/lemma roots = 711
- post-#276 FFBBP source-only module cohorts = 212
- post-#276 OoL theorem-value-erased frontier contacts = 522
- post-#276 RHKG relations = 311826
- framework output -> Lean theorem authority = FORBIDDEN

RESEARCH / CONTROL FIREWALL
- latest independent bounded research evidence = PR #223
- merged first-contact atlas evidence = PR #273 / EXPERIMENTAL_SIGNAL_ONLY
- frozen Control-v2 semantic authority = PR #117
- selected formal first break = E4A4-SCHUR-FB-05 (historical/frozen control semantics)
- R003 phase = DISCOVERY
- confirmatory execution = NOT AUTHORIZED
- terminal claim = RH_OPEN
<!-- RHRC_CURRENT_STATE_END -->

</details>

## Unified OPICA Round 7

[Unified proof-chain compression](research/RHRC/integration/opica_round7_unified_compression/README.md) is a separate discovery and qualification campaign over the integrated mathematical source. Preflight and exact-source launch are distinct. No candidate is admitted by the existence of this implementation.
