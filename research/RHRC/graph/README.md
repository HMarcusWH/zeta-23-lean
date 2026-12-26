# RHKG: repository knowledge graph

The 26 December [S5 transfer](../../S5Transfer/README.md) has its own import graph and compiler stage. The repository inventory classifies those sources separately from the root Lean modules. To inspect the proof, follow its [locked source inventory](../../S5Transfer/sources.json) and [axiom reports](../../S5Transfer/verification/Check.txt). The [finite replay](../../S5Transfer/replay/verify.py) reads the existing Round 6 constraint graph.

The [current verification guide](../../../docs/CURRENT_STATE.md) identifies the
proof and paper revisions. At the [merge of the 4 December edition](https://github.com/HMarcusWH/zeta-23-lean/tree/1da0bcb38aad454cb84682053bccc2118dcfe065),
the committed [file inventory](generated/repository_files.jsonl) covered 7,297
of 7,393 tracked paths. All 96 omitted files belong to the December edition.
Its records for `docs/CURRENT_STATE.md` and `papers/README.md` also point to
earlier blobs. See the [release audit](../../../docs/DOCUMENTATION_AUDIT_2026-12-05.md)
for the update and the [latest-edition index](../../../papers/README.md#latest-editions) for manuscripts.

To reproduce the generated research graph at a supported source revision, use
`research/RHRC/tools/materialize_derived_state.py --write` followed by
`--check` on the exact reviewed source. Publish only the generated-path delta
accepted by the [integrated validator](../integration/documentation_combined/merge_all_scope.py);
do not replace frozen historical products or matched registered dependency shards.

## Round 6 constraint queries

The [Round 6 constraint graph](../integration/opica_round6/README.md) adds
explicit source-scoped route deductions and countercontrols to the final
research map. Its [constraint register](../integration/opica_round6/CONSTRAINTS.json)
and [query implementation](../integration/opica_round6/constraint_graph.py)
retain distinct edge semantics. A `depends_on` list supplies joint inputs,
reported by the query as `JOINT_INPUT` edges; reachability through those edges
does not discharge the premises.

Use the [bounded graph example](../../../docs/EXAMPLES.md#infrastructure-replay)
to inspect the stored route requiring `ACTUAL_UPPER` and
`PAPER_ROUTE_VALIDATION`. It is a query of a committed graph, not a new Lean
proof or a complete graph rebuild. Compiler `USES_CONSTANT`, source mentions,
module imports, countermodel refutations and research route requirements have
different evidential roles. The [reproduction guide](../../../docs/REPRODUCIBILITY.md)
explains the independent canonical freshness check.

Use the [repository map](../../../docs/REPOSITORY_MAP.md) for a question-by-question
index of graph products and the [dated snapshot](../../../docs/CURRENT_STATE.md)
for active source scope. The [project guide](../../../docs/PROJECT_GUIDE.md)
explains the mathematics; the [framework guide](../../../docs/FRAMEWORKS.md)
explains assurance and composition. The project records manual admission of RH and Step 4 as pending.

Read [CONSTITUTION.md](CONSTITUTION.md) and [GRAPH_CONTRACT.md](GRAPH_CONTRACT.md)
before interpreting edges. File coverage, import reachability, compiler uses,
registered theorem bindings, projection overlaps and document links have different
meanings. A graph contact or shared dependency is not a mathematical implication.

The [manual follow-up map](OPICA_FOLLOWUP_CURRENT_STATE.md) is scoped human
navigation for the original package. Generated JSON/JSONL records retain their
producer, source and disposition fields. Rebuild them through the canonical
[materializer](../tools/materialize_derived_state.py), not manual edits.
The implementation phases below preserve the graph's development history;
old phase counts and active-PR labels are historical, not live status.

<details>
<summary>Preserved historical account and checkpoint wording</summary>

The dates, counts, active-PR labels and next steps below belong to their original checkpoints.
Use the dated navigation above for the repository-wide reading path.

# RHRC Repository Knowledge Graph (RHKG)

RHKG is a deterministic, derived integration layer over the repository's existing
formal, control, research, and historical authority surfaces.

**It is not a proof layer and it cannot promote mathematical claims. RH remains OPEN.**

The governing document is [CONSTITUTION.md](CONSTITUTION.md).

## OPICA follow-up orientation (PR #294)

Use the [manual OPICA route map](OPICA_FOLLOWUP_CURRENT_STATE.md) for orientation,
and the [current root ledger](../integration/opica_followup/continuation/2026-10-22/ROOT_LEDGER_100.json) and [current module status](../integration/opica_followup/continuation/2026-10-22/MODULE_STATUS.md)
for current scoped results, candidates and unfinished obligations.
The [continuation guide](../integration/opica_followup/continuation/2026-10-22/README.md) links the current-stage handover and exact receipts.
This navigation view is separate from the generated compiler dependency DAG;
current aggregate/full-release acceptance, RH and Step 4 remain OPEN.

## Phase 1

Phase 1 provides:

- complete tracked-file census and deterministic file classification;
- trust-zone classification independent of file class;
- mechanical nodes for control objects, historical deltas, research executables,
  fixtures, and workflow definitions;
- one local `LeanModule` node for every tracked Lean source;
- import edges parsed by the shared comment-aware parser also used by the
  arithmetic firewall;
- explicit external-module targets for non-local Lean imports;
- exact normalized mirrors of `CLAIM_REGISTRY.json` and `ROUTE_REGISTRY.json`;
- entrypoint reachability views;
- unresolved/deferred semantic-work reporting;
- byte-deterministic generated outputs;
- fail-closed validation in the main RHRC suite.

Phase 1 intentionally does **not** create declaration-level theorem dependencies,
claim promotion, authority resolution, GitHub history, dead-route semantics, or
research preflight. Those belong to later constitutional phases.

## Phase 2A

Phase 2A now normalizes the complete registered proved theorem surface without
widening theorem authority:

- `REGISTERED_THEOREM_BINDINGS.json` exactly mirrors all current
  `PROVED_UNCONDITIONAL` registered claims;
- `Zeta23/RHRC/RegisteredClaimBindings.lean` explicitly `#check`s and
  `#print axioms` for every one of those theorems;
- one `LeanDeclaration` node exists for every complete registered binding;
- exact `LeanModule DECLARES LeanDeclaration` relations use the registered
  source file/module;
- exact `LeanDeclaration PROVES RegisteredClaim` relations use the complete
  binding manifest;
- generated `THEOREM_CLAIM_MAP.json` has scope
  `ALL_PROVED_UNCONDITIONAL_REGISTERED_CLAIMS`;
- the unlinked set is required to equal the OPEN claim set exactly;
- the older `R003_PROMOTED_BINDINGS.json` and
  `Zeta23/CCM/ClaimBindings.lean` remain intact as an independently checked
  historical subset.

At the current state this means 75 proved registered claims are bound and the
three OPEN claims `C_RH`, `R001_PRIME_UPPER`, and
`R002_WINDOWED_VISIBILITY` are intentionally unbound.

Phase 2A deliberately stopped before declaration-level dependency extraction.

## Phase 2B

Phase 2B adds compiler-derived declaration dependencies without widening theorem
authority:

- `Zeta23/RHRC/DeclarationDependencyExport.lean` interrogates the elaborated Lean
  environment rather than source text or module imports;
- `research/RHRC/tools/lean_dependency_extract.py` deterministically checks the
  checked-in compiler receipt against the current Lean environment;
- recursion follows the local `Zeta23` dependency closure rooted at all registered
  proved declarations, while external Lean/Mathlib constants are retained as
  auditable boundary nodes and are not recursively expanded;
- `LeanDeclaration` is generalized into `REGISTERED_CLAIM_ROOT`,
  `LOCAL_DEPENDENCY`, and `EXTERNAL_BOUNDARY` graph roles;
- exact `LeanDeclaration USES_CONSTANT LeanDeclaration` relations use
  `LEAN_ENV_EXACT` provenance and distinguish use in declaration type, value/proof
  body, and structural declaration metadata;
- `THEOREM_DEPENDENCY_CLOSURE.json` exposes direct/transitive registered-root
  dependency closures for research queries.

`IMPORTS` remains module availability and is not treated as `USES_CONSTANT`.
Dependency-only declarations cannot receive `PROVES` edges. Genuine
expression-level self dependencies are retained when the compiler reports them;
structural self-membership bookkeeping is not promoted into a usage edge.

A materialized Phase 2B state requires the checked-in compiler receipt to match a
fresh extraction from the pinned Lean environment and all generated graph products
to be byte-current. The bootstrap-pending marker is transitional only and is not a
valid steady state.

The materialized receipt currently records **75 registered roots**, **3,064 local
dependency declarations**, and **4,425 external-boundary declarations**: **7,564
declarations total** with **270,951 exact declaration dependency relations**. The
first sealed extraction completed the Lean exporter in 126.71 seconds; Python
receipt parsing took 0.40 seconds. These are measured properties of the current
receipt, not theorem counts beyond the registered-root authority surface.

External compiler-boundary modules are tracked separately from syntactic Lean
`IMPORTS` targets. A declaration dependency on a constant from an external module
does not imply that a local source file directly imports that module.

The graph remains a derived integration layer and **RH remains OPEN**.


## Phase 2C

Phase 2C consumes the exact Phase-2B compiler closure as a **research-analysis
surface**. It does not add Lean theorem authority.

`DEPENDENCY_FARMING_COHORTS.json` defines deterministic route selectors and
explicit proved-root cohorts. Every explicit member must resolve to the complete
registered `PROVED_UNCONDITIONAL` binding surface; OPEN or unknown claims fail
closed.

The generated research views are:

- `DEPENDENCY_KERNEL_ATLAS.json`: project-local declarations annotated by the
  registered roots and research cohorts that reach them;
- `DEPENDENCY_COHORT_OVERLAP.json`: exact cohort unions, intersections,
  per-member subtraction shells, pairwise overlaps, and exact set containments;
- `DEPENDENCY_SIGNATURE_CLASSES.json`: SHA-256 fingerprints of sorted local
  dependency closures, exact-equal closure classes, and strict closure
  containments.

The analysis deliberately separates the project-local kernel from external
Mathlib/Lean boundaries. Shared dependencies, equal closures, set containment,
high reach, and cohort membership are structural facts about the checked proof
implementation; none imply theorem equivalence, logical implication, mathematical
importance, or claim promotion.

A read-only query surface is available:

```bash
python research/RHRC/tools/query_dependencies.py --claim R001_PRIME_UPPER_EQUIV_RH
python research/RHRC/tools/query_dependencies.py --compare \
  R001_PRIME_UPPER_EQUIV_RH \
  AUDIT_GLOBAL_BOTTOM_RESIDUAL_EXCLUSION_RH_EQUIVALENCE
python research/RHRC/tools/query_dependencies.py --intersect RH_EQUIVALENCE_SURFACE
```

The primary Phase-2C research question is whether differently presented
RH-equivalent results share a nontrivial project-local dependency kernel after
their theorem-specific shells are subtracted. A negative result is informative:
it falsifies the naive implementation-level common-kernel hypothesis.

**RH remains OPEN.**

## Phase 2D

Phase 2D quotients the exact Phase-2C RH-equivalence dependency surface rather
than adding another theorem layer.

It fixes the current target cohort to the three proved RH-equivalent roots and
partitions their **root-excluding** project-local dependency closures into exact
membership atoms `A/B/C/AB/AC/BC/ABC`.

The generated products are:

- `DEPENDENCY_COHORT_ATOMS.json`: exact Venn-style dependency atoms;
- `DEPENDENCY_KERNEL_QUOTIENT.json`: factual module/kind/visibility profiles of
  those atoms;
- `DEPENDENCY_BRIDGE_FRONTIERS.json`: exact compiler `USES_CONSTANT` edges
  crossing atom boundaries, plus a separate containment-frontier probe from the
  global-bottom arithmetic residual back into the canonical prime-remainder
  normal-form substrate.

The compiler edge direction is always

```text
source declaration -> used constant
```

and is never reversed for narrative convenience.

Registered theorem-root endpoints are excluded from the
`bridge_candidate_eligible` subset. That subset is a discovery filter only; a
frontier edge is not a theorem implication and a small frontier is not a proof
that one missing lemma closes the mathematics.

The frozen research receipt
`research/RHRC/receipts/RHKG_POST259_KERNEL_FIRST_CONTACT_2026_09_24.json`
preserves the merged #259 first-contact counts and source Git objects without
turning those historical measurements into live theorem authority.

Additional read-only queries:

```bash
python research/RHRC/tools/query_dependencies.py --atoms RH_EQUIVALENCE_SURFACE
python research/RHRC/tools/query_dependencies.py --frontier RH_EQUIVALENCE_SURFACE
python research/RHRC/tools/query_dependencies.py --path \
  AUDIT_GLOBAL_BOTTOM_RESIDUAL_EXCLUSION_RH_EQUIVALENCE \
  Zeta23.CCM.canonicalSourceChannelEnergy_eq_neg_primeRemainder_sub_budget
```

The Phase-2D research question is no longer merely whether a common kernel
exists. It asks where theorem-specific dependency shells attach to shared
structure and where the live global-bottom arithmetic endpoint first crosses
into the canonical prime-remainder substrate.

**RH remains OPEN.**

## Phase 2E

Phase 2E asks whether the Phase-2C/2D shared dependency structure survives when
the graph stops traversing theorem VALUE bodies.

The compiler receipt is unchanged. Phase 2E derives four deterministic traversal
projections from the exact `used_in_type`, `used_in_value`, and
`used_in_structure` flags already sealed by Phase 2B:

- `ANY`: the existing Phase-2D traversal over every compiler dependency edge;
- `TYPE_ONLY`: homogeneous traversal over TYPE edges only;
- `VALUE_ONLY`: homogeneous traversal over VALUE edges only;
- `THEOREM_VALUE_ERASED_SUPPORT`: TYPE and STRUCTURE edges are always followed,
  while VALUE edges are followed only when the source declaration is not a
  `THEOREM`.

The last projection is deliberately named narrowly. It erases traversal through
Lean theorem proof bodies while retaining definitional VALUE bodies needed by
the support graph. It is **not** a semantic dependency graph, a statement-meaning
graph, or a logical implication graph.

The generated products are:

- `DEPENDENCY_PROJECTION_SUMMARY.json`: count/hash summaries for all 75 proved
  registered roots and all existing farming cohorts;
- `DEPENDENCY_PROJECTION_QUOTIENTS.json`: exact A/B/C quotient atoms for the
  existing `RH_EQUIVALENCE_SURFACE` under each projection;
- `DEPENDENCY_PROJECTION_FRONTIERS.json`: exact projected cross-atom frontiers
  and a neutral `LEFT_ONLY / RIGHT_ONLY / SHARED` comparison of the canonical
  prime-remainder and global-bottom arithmetic closures.

The `ANY` projection is a regression baseline and must reproduce the sealed
Phase-2D results exactly. Other projections are allowed to change containment
relations; the pair comparison therefore reports one of `EQUAL`,
`LEFT_STRICT_SUBSET`, `RIGHT_STRICT_SUBSET`, or `INCOMPARABLE` rather than
assuming the Phase-2D strict containment survives.

Read-only queries accept an optional projection:

```bash
python research/RHRC/tools/query_dependencies.py \
  --claim R001_PRIME_UPPER_EQUIV_RH \
  --projection THEOREM_VALUE_ERASED_SUPPORT

python research/RHRC/tools/query_dependencies.py \
  --atoms RH_EQUIVALENCE_SURFACE \
  --projection THEOREM_VALUE_ERASED_SUPPORT

python research/RHRC/tools/query_dependencies.py \
  --frontier RH_EQUIVALENCE_SURFACE \
  --projection VALUE_ONLY
```

Omitting `--projection` preserves the existing `ANY` behavior.

Phase 2E remains research-only. A small projected frontier is not a missing
theorem, a large projected frontier does not falsify an RH route, and no
projection can promote a registered claim.

**RH remains OPEN.**


## PR validation versus materialized snapshots

RHKG generated products are deterministic, disposable views. Their checked-in
bytes describe a **materialized repository state**. Because the file census
includes exact Git blob identities for subject files, an ordinary PR that changes
a Lean source, document, workflow, registry, or other tracked subject file will
necessarily make those checked-in snapshots stale before materialization.

That byte drift is not by itself a theorem or PR-validity failure.

CI therefore separates two questions:

1. `python-rhrc` runs claim, firewall, regression, graph-unit, FFBBP-unit, OoL-unit,
   control, integration, and countermodel checks without demanding that the
   pre-existing checked-in derived snapshots already describe the new PR tree.
2. `rhkg-compiler-receipt` sets up Lean, regenerates the **complete derived-state
   chain in dependency order from the exact PR head**, and then runs the strict
   byte-current checks and RHKG validation on those regenerated products.

The shared entry point is:

```bash
python research/RHRC/tools/materialize_derived_state.py --write
python research/RHRC/tools/materialize_derived_state.py --check
```

The pipeline regenerates, in order, the registered compiler dependency receipt,
RHKG graph products, source-candidate exactification, FFBBP assurance,
source-only compiler dependencies, and the OoL phase atlas.

Checked-in generated products may still be refreshed in a final steady-state
materialization commit when the project wants the repository snapshot itself to
be current. The blocking PR gate, however, validates **regeneratability and the
resulting exact PR-head state**, rather than requiring every first-pass PR commit
to hand-carry generated churn.

This preserves Article XXXIII's deterministic byte-equality requirement for a
materialized state while removing a structurally guaranteed false-red condition
from ordinary PR validation.


## Commands

From the repository root:

```bash
python research/RHRC/graph/build.py --check
python research/RHRC/graph/validate.py
```

To regenerate after an intentional graph-affecting repository change:

```bash
python research/RHRC/graph/build.py --write
python research/RHRC/graph/validate.py
```

Generated products live under `research/RHRC/graph/generated/`. Phase 2B adds
`THEOREM_DEPENDENCY_CLOSURE.json`; Phase 2C adds the dependency kernel atlas,
cohort-overlap view, and signature classes; Phase 2D adds dependency atoms,
kernel quotient, and bridge frontiers; Phase 2E adds dependency projection
summaries, quotients, and frontiers. The compiler-derived receipt lives separately
under `research/RHRC/graph/compiler/` and is checked by Lean CI before RHKG
consumes it. Generated graph products remain non-authoritative views and mirrors.
If a generated record disagrees with an authoritative or compiler-derived source,
the generated graph is wrong.

Relations are one logical dataset stored as 16 fixed shards,
`generated/relations/relations-<k>.jsonl` for `k` in `0123456789abcdef`. A
relation goes to the shard named by the first hex digit of its sha256 id, and
each shard is sorted by id. Concatenating the shards in key order therefore
gives the single sorted relation stream that used to be `relations.jsonl`. The
split keeps every file far below GitHub's 100 MiB per-file limit. `build.py`
always writes all 16 shards, even empty ones. `validate.py` reads them as one
set and checks that each row is in its key shard, that ids are strictly
increasing within a shard, that each shard stays under 50 MiB, and that the
legacy monolithic file is absent.


## Final semantic-closure pass

The repository-accounting closure layer adds three deterministic products:

- `lean_source_declarations.jsonl` — a source-navigation census of named Lean
  declaration commands across every local Lean module;
- `MODULE_SEMANTIC_CLOSURE.json` — one entry for every local Lean module,
  including explicit dispositions for every module outside the declared
  entrypoint closures;
- `DOCUMENT_SEMANTIC_CLOSURE.json` — one entry for every
  `DOCUMENTATION`/`LIVING_SSOT` file, with document role and exact textual
  claim/route navigation hints.

The source-declaration surface is intentionally separate from the exact compiler
dependency surface. It makes potentially forgotten source declarations
discoverable, but only the sealed compiler receipt may generate
`LeanDeclaration USES_CONSTANT LeanDeclaration` edges.

Document `MENTIONS` edges use `TEXTUAL_HINT` provenance and carry no
mathematical authority.

The generated unresolved report now distinguishes closed repository accounting
from deeper semantic work that remains optional/future. RH remains OPEN.


## Integration-derived receipts

The candidate-exactification products under
`research/RHRC/integration/generated/` are declared generated products in the
repository graph but are owned by
`research/RHRC/integration/candidate_exactify.py`. RHKG indexes them and records
their producer while excluding their bytes from the subject digest. This avoids a
self-referential graph/receipt hash cycle. They remain discovery-only and carry no
theorem authority.


## FFBBP assurance receipt

The repository also declares
`research/RHRC/ffbbp/generated/RHKG_CANDIDATE_REDUCTION_ASSURANCE.json` as an
externally generated graph-covered product. The producer is
`research/RHRC/ffbbp/rhkg_assurance.py`. RHKG records the file and producer but
does not include the generated bytes in the subject digest.

The report is a finite-snapshot reduction-assurance object, not a theorem or
mathematical implication edge.


Round 4 adds exact reviewed path rules and standalone module roles through
`integration/opica_round4/BUILD_MANIFEST.json`. Original rule objects and old
semantic roles are preserved. Applications and closure alternatives are
external source-bound views; graph reachability does not promote them to
mathematical implication or RH closure.


</details>
