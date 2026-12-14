# Family003 V10: complete source audit and compatibility continuation

V10 reconstructs the exact historical V9 receipt before applying three new,
authenticated manifests. No V1–V9 manifest or historical source evidence is
rewritten. The original upstream checkouts remain untouched; only the separate
effective compilation stage receives these transformations.

| Source boundary | Identity |
| --- | --- |
| External source | `231fff3d84657fd4e36282e32c099d048bbe6b68` |
| External source tree | `a5b0bb52896770a26d9f7f02c1e5f78238a4aff7` |
| Family003 compiler | `leanprover/lean4:v4.35.0` |
| Family003 Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Exact V9 effective inventory | `6868570249e16d3818f185dadfd2f0283a90bf79419d5b96c8458dbd55ef7474` |
| Complete V10 effective inventory | `6b7a115a684a2474a6f46b167cc7333bf93412c336d7a56985ce4d290fcae0d7` |

The host repository remains on its separate Lean 4.33.0-rc2 epoch.

## Audited scope

`audit.py` calls the original qualification driver's `source_closure()` and
authenticates every original source byte against the frozen upstream receipt.
It then reconstructs every V1–V10 postimage and checks the complete effective
inventory. It also checks the pinned Mathlib API source and independently
reconstructs the import graph used to order the compiler preflight.

| Library | Authenticated modules |
| --- | ---: |
| OAI | 2,924 |
| RellichKondrachov | 15 |
| PrimeNumberTheoremAnd | 4 |
| Total | 2,943 |

The retained report is `evidence/family003-compatibility-audit-v10.json`. Its
module inventory accounts for all 2,943 modules individually, including source
hashes, effective hashes and lexical scan counts. This is a content audit of the
authenticated closure, not a truncated GitHub tree search.

## Exact repairs

| New repair family | Modules | Source sites | Declaration headers |
| --- | ---: | ---: | --- |
| QuasiMeasurePreserving alias consumers | 8 | 18 | All 376 byte-identical |
| Multiline singleton continuations | 13 | 24 | 124 byte-identical; two recorded notation refinements |
| V10 delta | 21 | 42 | 500 byte-identical; two notation refinements |

Together with the ten historical V9 modules, V10 modifies 31 of the 2,943
effective modules. All other source bytes and the original source population
remain unchanged.

### QuasiMeasurePreserving

The pinned Mathlib declares the structure and its projections in
`MeasureTheory.QuasiMeasurePreserving`. Old `Measure.QuasiMeasurePreserving`
names remain deprecated aliases. Field notation through that alias fails for
`measurable`, `absolutelyContinuous`, `comp` and `ae_eq_comp`; fully qualified
applications of the same constants compile with the same arguments.

The known CI failure in `Reciprocity.KubotaCharacter` exposed the first two
applications. Following the aliased return types through the complete import
closure found the corresponding uses in `ArbitraryCuspPullback`,
`CorrespondencePullback`, `CubeEigenrelation`, `PrimePowerGaussSums`,
`PrimeRecurrence`, `ResidualFourierBounds` and `ResidualFourierExpansion`.

`kubota-character-manifest.json` and
`quasi-measure-preserving-consumers-manifest.json` bind these exact call sites,
their original and effective Git blobs and SHA-256 hashes, replacement counts
and complete declaration-header inventories. The audit's 14 bare namespace
occurrences remain: eleven type-alias uses and three explicit deprecated
`ae_eq_comp` applications. Those uses generate deprecation warnings; the pinned
API controls distinguish them from the rejected field notation. Canonical
receivers produced by `MeasurePreserving.quasiMeasurePreserving` are unchanged.

### Multiline singleton syntax

The earlier singleton parser repairs did not exhaust this pattern. The source
scan found 33 multiline `Ideal.span` candidate expressions containing a lambda
or product. The final pinned parser probe checks their actual enclosing
declarations with the required Mathlib notation scopes. It reproduces all three
historical failures, identifies 24 further failing sites, and preserves six
original expressions that parse successfully.

For every candidate, the probe parses the fully repaired enclosing declaration
and then restores that original site individually. Thus a repair cannot be
justified by a different failing site in the same declaration. All necessary
sites fail with `expected '|'`; all 27 repaired enclosing declarations parse.
The 87 individual parser controls, their source and log hashes, and the six
preserved sites are bound by `singleton-continuation-manifest.json`. Parser
success does not establish elaboration or whole-module compilation.

The 13 repaired modules are `Descent.ActualSecondEnergy`,
`Descent.CanonicalChildSupport`, `Descent.SecondAdmissible`,
`Descent.SecondCanonicalChild`, `Descent.SecondCellParameters`,
`Descent.SecondPuncture`, `Descent.SecondSharpPuncture`,
`Descent.SecondSquarefree`, `Descent.SecondTripleBounds`,
`Energy.FirstRightAdmission`, `Moments.FirstMixedRightTransport`,
`RowCompletion.BranchDecoding` and `RowCompletion.ReflectedFibers`, under
`OAI.NumberTheory.DirichletL`.

Each repair spells the same element as
`Ideal.span (Singleton.singleton (element) : Set _)`. The element's exact bytes
are retained. The inferred set element type is the original ring type; the
repair does not impose an extra `O` or `Eis` alias.

**Two public headers have a recorded notation refinement.** These are
`swapped_modulus_factor` and `right_modulus` in `FirstMixedRightTransport`.
Their complete before/after header text and individual hashes are recorded.
The validator normalizes only the exact registered singleton expressions and
rejects every other header change. A separate generic Lean theorem proves
`Ideal.span {x} = Ideal.span (Singleton.singleton x : Set R)` by `rfl`; its
reported axioms are `propext` and `Quot.sound`. No hypothesis, conclusion,
element, quantifier or ring type is weakened. The valid singleton expression in
the `SecondCanonicalChild` header and the valid `FrequencyTwists` header remain
byte-identical.

## Validation and reproduction

The compatibility tests reject changed parent inventories, altered preimages or
postimages, missing/duplicate replacements, undeclared header refinements,
manifest digest changes, unregistered staged files and promoted source-only
receipts. They retain a separate exact reconstruction of the historical V9
receipt.

```bash
python -B verification/step4-pr333/integration-20261209/analytic/test_checks.py
python -O -B verification/step4-pr333/integration-20261209/analytic/test_checks.py

python -B verification/step4-pr333/integration-20261209/analytic/compatibility/audit.py \
  --libraries /path/to/libraries.json \
  --upstream /path/to/upstream.json \
  --mathlib /path/to/authenticated/mathlib \
  --out /new/path/to/audit.json
```

`libraries.json` maps the three library names to the original authenticated
checkouts prepared by `qualify_family003.py`. Run evidence, including the
bounded API probes and contextual parser source/logs, belongs outside the
governed source tree. Its hashes are retained in the manifests and the repair
execution evidence bundle.

The full stock driver authenticates the committed manifests and original
upstream state, stages the effective sources, verifies all 2,943 hashes, and
builds the 29 edited OAI modules in dependency postorder. Lake derives each
actual dependency closure. The existing qualification driver must then compile
the full Nonvanishing declaration, receivers, independent expected types,
selectors and populations, and complete the separate closure, alternate and
repeat checks.

All effective-source receipts remain `APPLIED_SOURCE_ONLY`, with
`proof_acceptance=false` and `canonical_admission=false`. The API and parser
controls establish their precise compatibility scopes; they do not supply a
whole-module or endpoint acceptance receipt. RH, C1 and the independent Step 4
supplier remain OPEN.
