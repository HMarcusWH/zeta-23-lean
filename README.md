# Zeta23 · The Riemann hypothesis in Lean 4

**Six checked theorems conclude Mathlib’s `RiemannHypothesis` without hypotheses.** Five use arithmetic developed by Levent Alpöge with Claude and ported from Anthropic’s compact formalization. One uses OpenAI’s tensor comparison argument. Lean checked all six at the revisions below. Nanoda also checked the first five.

[Proof catalog](PROOFS.md) · [Verification records](verification/README.md) · [Reproduce a proof](docs/REPRODUCIBILITY.md#six-checked-endpoints) · [Referee edition](papers/2026-12-04/master/README.md) · [Current status](docs/CURRENT_STATE.md)

These are six ways to reach the same statement across **two arithmetic lineages**. Several proofs share substantial inputs. The project keeps [manual admission of RH, C1 and Step 4](docs/CURRENT_STATE.md#exact-mathematical-and-evidence-boundary) open. Independent mathematical review of the referee edition is also open.

## Integrated terminal routes

An endpoint is a named theorem whose conclusion is exactly `RiemannHypothesis`. Each source link opens the checked revision. The original route labels I, II and III are preserved.

| Endpoint | How the argument closes | Verification |
| --- | --- | --- |
| [I · Compact/Perron](https://github.com/HMarcusWH/zeta-23-lean/blob/75c200a9c90f96c5b67e468afd1d8a3afeda4188/Zeta23/RHReference/CompactEnergyAdapter.lean) | A fixed zero-free strip and Perron transfer give the spectral contradiction. | [Lean + Nanoda · 27 Nov](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/45992350728) |
| [Compact-window spectral](https://github.com/HMarcusWH/zeta-23-lean/blob/e8626e4f5545951d74d32d2efa1f8032b25b5b74/Zeta23/RHReference/CompactWindowAdapter.lean) | Compact arithmetic supplies the prime-power windows for the even/odd argument. | [Lean + Nanoda · 29 Nov](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257894687) |
| [Compact-window displacement](https://github.com/HMarcusWH/zeta-23-lean/blob/e8626e4f5545951d74d32d2efa1f8032b25b5b74/Zeta23/RHReference/CompactDisplacementAdapter.lean) | The same windows rule out positive displacement from the critical line. | [Lean + Nanoda · 29 Nov](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46257894687) |
| [II · Native spectral](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/Zeta23/RHReference/NativeDirectWindowAdapter.lean) | Weighted rate transfer supplies the windows for the even/odd argument. | [Lean + Nanoda · 1 Dec](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) |
| [III · Native displacement](https://github.com/HMarcusWH/zeta-23-lean/blob/4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af/Zeta23/RHReference/NativeDirectDisplacementAdapter.lean) | The native windows contradict the energy growth forced by positive displacement. | [Lean + Nanoda · 1 Dec](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/46622703003) |
| [Tensor comparison](https://github.com/HMarcusWH/zeta-23-lean/blob/9b8e3bf5a7111ec0c03d9b7f2b3a90f2be694788/research/S5Transfer/S5Transfer/Tensor.lean) | Incompatible upper and lower bounds force critical-line confinement. Specializing to the rational field gives RH. | [Lean · 26 Dec](research/S5Transfer/verification/Check.txt) |

The [catalog of 29 named RH declarations](PROOFS.md) distinguishes these six from [23 research variants](PROOFS.md#research-variants), including the D3 weighted benchmark. The dates above refer to checks in 2026. Some imported files have since changed. For a fresh check, use the pinned sources and toolchains.

## The proof route

Suppose a nontrivial zero lies off the critical line. What would it force us to observe? Zeta23 develops two answers that can use the same arithmetic estimate.

* **Spectral argument.** An off-line zero produces a detectable signal. Tracking that signal through the even and odd finite Weil forms leads to a contradiction with the arithmetic bound.
* **Displacement argument.** An off-line zero forces a positive rate of energy growth. The arithmetic bound makes that rate impossible.

The [mathematical guide](docs/PROJECT_GUIDE.md) explains how the two arguments work, why the window estimates have to cover the same scales and how the tensor route differs. The [four-step programme](docs/PROJECT_GUIDE.md#the-four-steps) traces the original construction from a zero to a contradiction.

## Arithmetic and attribution

* [Anthropic’s upstream Zeta23](UPSTREAM_README.md) formalizes results on the proportion of zeros that are simple and on the critical line. This fork retains those results and develops the finite Weil, spectral, displacement and rate-transfer arguments. See the [upstream audit](UPSTREAM_AUDIT.md), [formalization metadata](formalization.yaml), [license](LICENSE) and [notice](NOTICE).
* The first five endpoints above use the [compact arithmetic port](Zeta23Arithmetic/PORT_NOTICE.md). The [attribution notice](Zeta23Arithmetic/NOTICE) describes Anthropic’s rewrite of Alpöge’s proof. The port omits the upstream terminal RH and GRH declarations. Route I uses [one fixed strip](Zeta23Arithmetic/NativePrincipal.lean) at a chosen threshold. Quantifying that bound over every threshold above one half already gives RH.
* The [tensor construction](research/S5Transfer/S5Transfer/Tensor.lean) uses four results from the [included OpenAI sources](research/S5Transfer/OAI). Zeta23 adapts the comparison argument locally and specializes the conclusion to RH. The [source inventory](research/S5Transfer/README.md#provenance) records the exact revisions.

## Build, reproduce and cite

Choose the theorem first. The default `lake build` follows the [upstream root](Zeta23.lean). The six endpoints have separate build instructions.

| Task | Start here |
| --- | --- |
| Rebuild a compact or native endpoint | [Route I](docs/REPRODUCIBILITY.md#route-i) · [Compact windows](docs/REPRODUCIBILITY.md#compact-window-fallbacks) · [Routes II and III](docs/REPRODUCIBILITY.md#routes-ii-and-iii) |
| Check the tensor proof locally | [Tensor RH only](docs/REPRODUCIBILITY.md#tensor-rh-only) · [Full S5 build](docs/REPRODUCIBILITY.md#full-s5-build) |
| Audit a result | [Exact statements and assumptions](PROOFS.md#six-checked-endpoints) · [Compiler and checker evidence](verification/README.md) |
| Cite a theorem or paper | [Citation guide](docs/REPRODUCIBILITY.md#citation) · [Repository citation](CITATION.cff) |

For a quick check of the archived tensor and S5 records, run this from the repository root. It verifies the recorded files against their source lock without invoking Lean.

```sh
python3 -I -B research/S5Transfer/verify_receipt.py
```

## Referee edition and formal verification

The [four-volume referee edition](papers/2026-12-04/master/README.md) of *Canonical Weil Forms and Arithmetic Rate Transfer* presents Routes II and III. The [correspondence report](papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md) explains which of the [842 numbered journal and companion entries](papers/2026-12-04/master/Canonical_Weil_Statement_Map_2026-12-04.csv) use Lean or conventional reasoning. See the [independent review questions](papers/2026-12-04/master/Canonical_Weil_Independent_Review_2026-12-04.md).

The [publication index](papers/README.md#latest-editions) covers 52 research manuscripts, including 17 foundational works and Papers I–XXXV. The [paper-to-source map](docs/RESULTS_AND_FORMALIZATION.md) connects statements to the relevant Lean modules and verification records.

## Order-one S5 · 26 December 2026

The [tensor proof](research/S5Transfer/S5Transfer/Tensor.lean) gives RH first. RH implies zero displacement, and Zeta23’s rate theorem then yields [`S5Abs 1` and `S5Contract 1 0`](research/S5Transfer/S5Transfer/Closed.lean) without hypotheses. Using these conclusions to prove RH again would be circular.

An independent arithmetic derivation of the bound remains a research goal. The [final-moment implication](docs/RESULTS_AND_FORMALIZATION.md#order-one-s5) still requires the uniform expansion in equation (6) to reach equation (10).

## Choose a reading route

| Interest | Guide |
| --- | --- |
| Mathematical development | [Project guide](docs/PROJECT_GUIDE.md) · [Glossary](docs/MATHEMATICAL_GLOSSARY.md) · [What failed](docs/PROJECT_GUIDE.md#what-failed-and-what-would-justify-reopening-it) |
| Lean sources and dependencies | [Repository map](docs/REPOSITORY_MAP.md) · [Claim and evidence policy](research/RHRC/DOCUMENTATION_AUTHORITY.md) |
| Encabulator and OPICA | [Finite replay](research/S5Transfer/replay/verify.py) · [Frameworks](docs/FRAMEWORKS.md) · [Graph guide](research/RHRC/graph/README.md) |
| Contributing | [Agent and contributor instructions](AGENTS.md) · [Working guide](docs/AGENT_GUIDE.md) |

## What is in the repository

The [source map](docs/REPOSITORY_MAP.md#where-the-work-lives) locates the inherited analytic library, finite Weil forms, exceptional-zero detectors, arithmetic ports, research directories and verification scripts. The [integration index](research/RHRC/integration/README.md) traces the OPICA campaigns.

### Using results outside this attempt

The [component catalog](docs/REUSABLE_COMPONENTS.md) and [worked examples](docs/EXAMPLES.md) cover Gram witnesses, Schur derivatives, kernel-safe completion, exact-data positivity and stopping-cover duality.

### Read a claim with its evidence

For a theorem, inspect the statement, hypotheses and exact checked revision. For numerical or search evidence, inspect the domain and reconstruction procedure. [Countermodels](research/RHRC/countermodels/README.md) and [abandoned routes](research/RHRC/DEAD_ROUTES.md) record which inferences failed.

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
