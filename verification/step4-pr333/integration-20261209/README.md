# PR333 integrated research source and qualification

This directory composes the nine reviewed 9 December 2026 source tranches,
preserves the frozen 186-unit registry, and supplies final-source verification
drivers. It does not change admission. `RH_OPEN`, `C1_OPEN`, and
`STEP4_INDEPENDENT_SUPPLIER_OPEN` remain in force.

The manifest is an authored execution plan. `NOT_EVALUATED` is deliberate:
execution receipts belong to the source commit actually run and are published
as external artifacts. Historical passing receipts retain their original
source, compiler, cache and kernel limitations.

## Authenticated source composition

`INPUTS.json` binds all 294 donor postimages, the nine original commits and
trees, 136 unchanged frozen expectation files, five unchanged original
registries, and the three repairs already present in PR333. The common donor
baseline is `35de178dbbca5700ec884f368ec7849075a296fe`.

| Tranche | Canonical donor | Paths |
|---|---|---:|
| GWIN and Family 003 controls | `cc0f9a14244821bc53dcba84b038290ebf9e349e` | 36 |
| S1-N2 | `364528e21488e9dd0a44911ddea0bcf39cfa0446` | 12 |
| S2 selected-prime consequences | `78fea0aa3360e6da3fcd3938b1f4c5aed09985b7` | 14 |
| S3 covariance and dependency cuts | `de98e31b037b9a1ba20e2d05718278254ba9ece7` | 7 |
| Canonical S4/S34+ consolidation | `87d30e9c530301f491de678e0ff41a104a3f3998` | 106 |
| S4.Q and M55 support | `76711b31b39578219718234b49ad35cf1a6fdf35` | 96 |
| S34 scalar repair | `1ac0305bae3fbbf0228482065a04d5bc387233d6` | 8 |
| S34 slack repair | `a5e63cd924c5c021bd724e3dd69ce4ff34c2d49b` | 10 |
| S5.P cofactor support | `ca5b813e02628feb66f314a4c0476f329a8dbbc0` | 5 |

The donor paths are mutually disjoint. Exactly two donor postimages require
reconciliation with the newer PR head: `replay_successor.py` and
`test_replay_checks.py`. They retain the current M43 repair pin and add the M50
repair pin and its regression. The remaining 292 donor postimages are exact.
The existing CharacterRampLine, M43ActualBlocks and PeriodTraceWitness repairs
are preserved byte for byte.

The divergent S4/S34+ successor `375a91c11d4aa71362db6439a675ec89b879c998`
remains an immutable historical sibling. Its duplicate executable interfaces
are not loaded beside the selected `87d30e9c` compatibility module. All
original evidence preserved by the selected donors remains available.

The arithmetic namespace policy adds only the 93 reviewed path/blob
exceptions needed by these inputs. Changed bytes, nearby unlisted paths,
frozen registry edits and generated-product edits remain rejected.
`SOURCE_CLASSIFICATION.json` records finite new file classes and unqualified
standalone-module roles; these classifications confer no proof authority.

## Frozen unit routing

`UNIT_ROUTES.json` carries all 186 original units, their exact original
statements, roles, prerequisites, mandatory/optional distinctions, and actual
executable candidate mappings. `check_integration.py` recomputes those fields
from the unchanged registry and candidate files, including the existing
versioned real-exponent S5.04d contract. It also verifies commit/tree identities,
all donor bytes, preservation origins, and final donor/fixture ancestry.

The 48 mandatory S5/S5.P roots correspond to 46 units, including 45 native and
three generic host roots. The separate S1.03 host root is not counted in that
denominator. Supplemental results are not counted as newly discharged original
units. Held native suppliers and terminals remain outside mandatory support.

## Source history and sealing

The source composition has two independently checked layers:

1. An authored arithmetic tree and its exact source seal descend from the
   preexisting arithmetic lineage. Donor and main ancestry are not introduced
   into this intermediate layer, preserving the historical common-base check.
2. An authored publication composition has exactly the ordered parents
   `[sealed arithmetic, unchanged publication main]`. Its final sealed tree
   retains the current PR head as first parent and the canonical donor heads
   as additional parents. This preserves actual fixture ancestry without
   implicitly accepting any donor path outside `INPUTS.json`.

The publication collision set remains exactly `FILE_CLASSES.json` and
`merge_all_scope.py`. Both source-policy validators, their exact parent/tree
checks, and the 77 active-product / 16 protected-shard boundary remain enforced.
New execution evidence must not be appended to a sealed repository tree.
Any later source repair requires a new reviewed seal and affected-scope replay.

Run the source gate at the exact checked-out commit:

```sh
python3 -B verification/step4-pr333/integration-20261209/check_integration.py \
  --repo . --head "$(git rev-parse HEAD)" --out /outside/source-composition.json
python3 -B -m research.RHRC.integration.documentation_combined.merge_all_scope --check
```

Omitting `--head` requests a labelled working-tree preparation check. Such a
receipt is not a committed-source receipt.

## Build epochs and qualification drivers

| Scope | Compiler / Mathlib | Driver |
|---|---|---|
| Compact analytic, arithmetic and generic supplements | Lean 4.35.0, `56a005855ea17e0b0958f73ec801ae140b0a1679` | `analytic/` and `geometry/` |
| Original host native and selected generic roots | Lean 4.33.0-rc2, `51e6992efd06126df61a496bebf8f49482a4e129` | `native/` |

`bootstrap_runtime.sh` authenticates the installed executable and objects
against the pinned official release archive before exposing its binary path.
`prepare_compact.sh` uses the existing authenticated source reconstruction and
removes only its own temporary historical checkouts. `bootstrap_packages.py`
fetches exact locked package revisions without `lake update`. Dependency-cache
acquisition is labelled separately from a clean dependency rebuild.

Each driver documents its exact commands, receipts, controls and limitations:

- [Analytic scopes](analytic/README.md): original S1, S2 and all seven GWIN
  roots; supplemental S1/S2/GWIN proofs; independent literal centering and
  Family 003 receiver fixtures; five Family 003 acceptance roots; exact type,
  binder, axiom, dependency and alternate checks. The external nonvanishing
  statement retains the full principal-character exception.
- [Geometry scopes](geometry/README.md): the nine canonical generic results
  and three compatibility APIs; five repaired scalar roots with their preserved
  fixture; three geometric interfaces; three common-prefix constructors;
  two Init-only M55 lemmas; three actual M55 applications; selected-prefix
  aggregate support. The S34.08 diagnostic compares the actual nominal source
  interface and the stronger literal witness interface without relabelling
  either as an independent supplier.
- [Native scopes](native/README.md): all 48 mandatory roots, three cofactor
  supplements, and the separate S1.03 host root. The full scoped gate requires
  two fresh pinned dependency rebuilds, runtime authentication, exact types,
  complete four-channel closures, and actual independent checker replay.

The central GitHub workflow is
`.github/workflows/step4-pr333-integrated-qualification.yml`. It checks out the
actual pull-request head, binds `STEP4_SOURCE_SHA` to that identity, and retains
logs on failure. Original qualification workflows continue to cover the
original frozen scopes. The central supplemental matrix is not a replacement
for that original-unit census.

Every central compact scope has two separate jobs. `compare_compact.py capture`
retains the receipt-bound fresh objects; its `compare` phase rereads the actual
objects, exact probes, logs and graphs from both artifacts. Its result is a
fresh-project repeat, with `full_qualification=false`: it does not convert a
downloaded dependency cache into an independently authenticated dependency
rebuild. The narrow original S3 checks also retain their missing closure and
alternate phases, and the selected-index checker retains its documented
export-retention limitation. The native full gate has its own stricter
dependency-rebuild and independent-checker requirements.

Repeats retain identical logical compiler paths. Lean can serialize diagnostic
filenames into an object even when its declarations and dependency graph are
unchanged. The local generic driver therefore builds each pass in a fresh
`work/active` directory and archives the completed directory as `run-1` or
`run-2`. Hosted repeats run on separate machines using the same logical runtime
and source paths; their job and artifact labels carry `a` or `b`. Object hashes
are compared without stripping, normalizing or rewriting any object bytes.

## Compatibility changes and evidence boundaries

The two retained `CountByIntegralChi` Pi-product rewrites are repaired only in
an authenticated disposable stage. The historical source and source lock stay
unchanged. The overlay authenticates its preimage, patch, postimage and original
receipt, and emits a distinct effective-source receipt. Downstream analytic
checks consume that effective identity.

The Family 003 project-epoch transport is similarly recorded separately from
its original upstream manifest and patched trees. Its local dependency-module
checks do not qualify the external nonvanishing root or four composed roots.
See the analytic compatibility manifests for precise source and execution
identities.

A successful Python control checks the verifier. A successful Lean import
checks that import. Stock acceptance, exact statement comparison, dependency
closure, fresh-project repetition, authenticated dependency repetition and
alternate kernel acceptance are separate recorded phases. A missing import,
disk failure, timeout, sandbox refusal or cancelled job is not a theorem
counterexample and is not proof acceptance. Historical receipts cannot be
relabelled as results at the integrated head.

## Mathematical boundaries retained

The integration does not construct the independent fixed-conductor APVK
supplier, S2.04's global selected-residue cancellation, universal
`M48Normalization`, or an affordable selected-family index certificate.
The universal normalization must cover every eligible family from the entire
scaled integral source, not only a selected generating set. The selected-index
contract retains its original cap and no added nonnegativity premise.

Common-prefix receipts preserve the externally fixed period, fitting family,
literal prefix and same completion while those identities are needed.
M55 retains both chain-clearing factors, the branching-character factor and
the original cost allowance. The S3 covariance replacement preserves its
statement and physical data; only a full transitive closure check can establish
the intended dependency separation. The narrow attributed `Data.short_forms`
allowance remains separate from strict independent normalization.

S2's closed 7/8 endpoint still requires amplitude or little-o information.
Family 003 restricted populations, the 5/48 versus 1/12 margin, and the
quadratic rebase are not full RH. None of these source changes alters main,
merges PR333, changes the original fixtures, or promotes a scientific claim.
