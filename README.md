# Zeta23 · The Riemann hypothesis in Lean 4

**Lean and Nanoda have checked seven declarations of Mathlib’s `RiemannHypothesis` without premises.** [Run 52383057227](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52383057227) checked all seven at [`f2df1d93`](https://github.com/HMarcusWH/zeta-23-lean/tree/f2df1d937f1da73bd216174cf21344da90aeea81) on 29 December 2026 UTC. The [archived index](verification/rh-six/archive/52383057227/index.json) identifies each job.

Earlier checks established the two groups separately. [Six endpoints](verification/rh-six/README.md) were checked at [`c60de92b`](https://github.com/HMarcusWH/zeta-23-lean/tree/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad). The [native Step 4 run](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52055154725) added [`throughGeneratedPair`](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/Finish.lean) at [`2a251714`](https://github.com/HMarcusWH/zeta-23-lean/tree/2a25171452c064798e05125f9ade28bcef574baf). Both runs report only `propext`, `Classical.choice` and `Quot.sound`.

[Proof catalog](PROOFS.md) · [Verification records](verification/README.md) · [Replay all seven](docs/REPRODUCIBILITY.md#all-seven-on-main) · [Open research](docs/PROJECT_GUIDE.md#independent-native-step-4) · [Referee edition](papers/2026-12-04/master/README.md) · [Current status](docs/CURRENT_STATE.md)

The seven endpoints share **two arithmetic lineages**. Five use arithmetic developed by Levent Alpöge with Claude and ported from Anthropic’s compact formalization. Two use OpenAI’s tensor arithmetic. In the seventh route, S5 and C1 use the comparison separately. Only the final deduction from C1 concludes RH. The project keeps [manual admission of RH, C1 and Step 4](docs/CURRENT_STATE.md#exact-mathematical-and-evidence-boundary) open. Independent mathematical review of the referee edition is also open.

## Integrated terminal routes

Each source link opens the theorem at the checked revision. The first five routes have separate Lean and Nanoda jobs. Both tensor jobs also ran Lean’s paranoid checker. I, II and III retain their original labels.

| Endpoint | How the argument closes | Verification |
| --- | --- | --- |
| [I · Compact/Perron](https://github.com/HMarcusWH/zeta-23-lean/blob/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad/Zeta23/RHReference/CompactEnergyAdapter.lean) | A fixed zero-free strip and Perron transfer give the spectral contradiction. | [Lean](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673831) · [Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673806) |
| [Compact-window spectral](https://github.com/HMarcusWH/zeta-23-lean/blob/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad/Zeta23/RHReference/CompactWindowAdapter.lean) | Compact arithmetic supplies the prime-power windows for the even/odd argument. | [Lean](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673901) · [Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673885) |
| [Compact-window displacement](https://github.com/HMarcusWH/zeta-23-lean/blob/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad/Zeta23/RHReference/CompactDisplacementAdapter.lean) | The same windows rule out positive displacement from the critical line. | [Lean](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673839) · [Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673800) |
| [II · Native spectral](https://github.com/HMarcusWH/zeta-23-lean/blob/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad/Zeta23/RHReference/NativeDirectWindowAdapter.lean) | Weighted rate transfer supplies the windows for the even/odd argument. | [Lean](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673880) · [Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673803) |
| [III · Native displacement](https://github.com/HMarcusWH/zeta-23-lean/blob/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad/Zeta23/RHReference/NativeDirectDisplacementAdapter.lean) | The native windows contradict the energy growth forced by positive displacement. | [Lean](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673877) · [Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673859) |
| [Tensor comparison](https://github.com/HMarcusWH/zeta-23-lean/blob/c60de92bdcee566dcf9436fc26fecb2dc8ed09ad/research/S5Transfer/S5Transfer/Tensor.lean) | Incompatible upper and lower bounds force critical-line confinement. Specializing to the rational field gives RH. | [Lean + Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/51996539046/job/160766673854) |
| [Native tensor Step 4](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/Finish.lean) | The tensor comparison supplies C1. The original generated even and odd trial pair then gives RH. | [Lean + Nanoda](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/52055154725/job/160955133397) · [Receipts](verification/native-tensor-step4/README.md) |

The [catalog of 30 named RH declarations](PROOFS.md) distinguishes these seven from [23 research variants](PROOFS.md#research-variants), including the D3 weighted benchmark. See [earlier checks](verification/README.md#earlier-checks) for the original per-route revisions.

## Native Step 4

The [new construction](research/NativeTensorStep4/README.md) turns a failed bound into a specific zero strictly to the right of a threshold. That zero forces excess at scales where the same gain would be at most $B$ and at least $B+1$. The argument uses the vendored OpenAI arithmetic directly.

| Checked first to last | What the proof supplies |
| --- | --- |
| [S5](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/S5.lean) | One admissible horizon for both estimates, giving `S5Abs 1 ∧ S5Contract 1 0`. |
| [C1](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/C1.lean) | Both parity bounds at one aperture with the original quartic cutoff, giving `CofinalMomentSliceVanishingErrorBounds`. |
| [Generated pair](https://github.com/HMarcusWH/zeta-23-lean/blob/2a25171452c064798e05125f9ade28bcef574baf/research/NativeTensorStep4/NativeTensor/Finish.lean) | The existing [Steps 1–3 receiver](Zeta23/RHReference/Step123MomentHandoff.lean) takes C1 to RH. |

S5 and C1 share the comparison and neither depends on the other. The [declaration traces](verification/native-tensor-step4/README.md) reach stock RH only at the final root. The [earlier tensor proof](research/S5Transfer/README.md) obtained RH before S5.

## Open research on independent Step 4

Can the same two bounds be obtained directly from the signed prime-power sums? The [research guide](docs/PROJECT_GUIDE.md#independent-native-step-4) develops a common energy estimate for S5 and C1. It isolates the correlations between different squarefree classes and describes a second approach through the repaired Möbius prefix. **Both estimates remain open.** They are outside the seven checked endpoints.

Here “native” refers to the project’s mathematical targets. A fully independent proof would also have to replace or bypass the [inherited analytic dependencies](verification/native-tensor-step4/README.md#source-provenance).

## The proof route

Suppose a nontrivial zero lies off the critical line. What would it force us to observe? Zeta23 develops two answers that can use the same arithmetic estimate.

* **Spectral argument.** An off-line zero produces a detectable signal. Tracking that signal through the even and odd finite Weil forms leads to a contradiction with the arithmetic bound.
* **Displacement argument.** An off-line zero forces a positive rate of energy growth. The arithmetic bound makes that rate impossible.

The [mathematical guide](docs/PROJECT_GUIDE.md) explains how the two arguments work, why the window estimates have to cover the same scales and how the two tensor routes differ. The [four-step programme](docs/PROJECT_GUIDE.md#the-four-steps) traces the original construction from a zero to a contradiction.

## Arithmetic and attribution

* [Anthropic’s upstream Zeta23](UPSTREAM_README.md) formalizes results on the proportion of zeros that are simple and on the critical line. This fork retains those results and develops the finite Weil, spectral, displacement and rate-transfer arguments. See the [upstream audit](UPSTREAM_AUDIT.md), [formalization metadata](formalization.yaml), [license](LICENSE) and [notice](NOTICE).
* The first five endpoints above use the [compact arithmetic port](Zeta23Arithmetic/PORT_NOTICE.md). The [attribution notice](Zeta23Arithmetic/NOTICE) describes Anthropic’s rewrite of Alpöge’s proof. The port omits the upstream terminal RH and GRH declarations. Route I uses [one fixed strip](Zeta23Arithmetic/NativePrincipal.lean) at a chosen threshold. Quantifying that bound over every threshold above one half already gives RH.
* The [tensor construction](research/S5Transfer/S5Transfer/Tensor.lean) uses four results from the [included OpenAI sources](research/S5Transfer/OAI). Zeta23 adapts the comparison argument locally and specializes the conclusion to RH. The [source inventory](research/S5Transfer/README.md#provenance) records the exact revisions.

## Build, reproduce and cite

Choose the theorem first. The default `lake build` follows the [upstream root](Zeta23.lean). The [combined workflow](.github/workflows/rh-six-main.yml) checks all seven at one revision using their respective toolchains.

| Task | Start here |
| --- | --- |
| Replay all seven on main | [Run Lean and Nanoda](docs/REPRODUCIBILITY.md#all-seven-on-main) · [Read the evidence requirements](verification/rh-six/README.md#run-the-kernels-on-main) |
| Check native Step 4 | [Read the evidence](verification/native-tensor-step4/README.md) · [Rebuild the three stages](docs/REPRODUCIBILITY.md#native-tensor-step-4) |
| Check the first six endpoints | [Read the receipt index](verification/rh-six/archive/51996539046/index.json) · [Select the six-route replay](verification/rh-six/README.md#run-the-kernels-on-main) |
| Rebuild a compact or native endpoint | [Route I](docs/REPRODUCIBILITY.md#route-i) · [Compact windows](docs/REPRODUCIBILITY.md#compact-window-fallbacks) · [Routes II and III](docs/REPRODUCIBILITY.md#routes-ii-and-iii) |
| Check the tensor proof locally | [Tensor RH only](docs/REPRODUCIBILITY.md#tensor-rh-only) · [Full S5 build](docs/REPRODUCIBILITY.md#full-s5-build) |
| Audit a result | [Exact statements and assumptions](PROOFS.md#seven-checked-endpoints) · [Compiler and checker evidence](verification/README.md) |
| Cite a theorem or paper | [Citation guide](docs/REPRODUCIBILITY.md#citation) · [Repository citation](CITATION.cff) |

From the repository root, check the combined run, both 27 December archives and the 26 December S5 records offline. These commands check saved evidence without invoking Lean.

```sh
python3 -I -B verification/native-tensor-step4/verify_archive.py
python3 -B verification/rh-six/verify_seven.py
python3 -B verification/rh-six/verify_archive.py
python3 -I -B research/S5Transfer/verify_receipt.py
```

## Referee edition and formal verification

The [four-volume referee edition](papers/2026-12-04/master/README.md) of *Canonical Weil Forms and Arithmetic Rate Transfer* presents Routes II and III. The [correspondence report](papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md) explains which of the [842 numbered journal and companion entries](papers/2026-12-04/master/Canonical_Weil_Statement_Map_2026-12-04.csv) use Lean or conventional reasoning. See the [independent review questions](papers/2026-12-04/master/Canonical_Weil_Independent_Review_2026-12-04.md).

The [publication index](papers/README.md#latest-editions) covers 52 research manuscripts, including 17 foundational works and Papers I–XXXV. The [paper-to-source map](docs/RESULTS_AND_FORMALIZATION.md) connects statements to the relevant Lean modules and verification records.

## Order-one S5 · 26 December 2026

The [tensor proof](research/S5Transfer/S5Transfer/Tensor.lean) gives RH first. RH implies zero displacement, and Zeta23’s rate theorem then yields [`S5Abs 1` and `S5Contract 1 0`](research/S5Transfer/S5Transfer/Closed.lean) without hypotheses. Using these conclusions to prove RH again would be circular.

The [27 December proof](#native-step-4) supplies the order-one bounds without using RH. It still relies on the OpenAI arithmetic. The [final-moment implication](docs/RESULTS_AND_FORMALIZATION.md#order-one-s5) still requires the uniform expansion in equation (6) to reach equation (10).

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
