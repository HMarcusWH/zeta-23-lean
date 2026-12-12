# Integrated analytic qualification

This directory supplies executable qualification for the reviewed analytic
additions. It does not modify the 186 frozen contracts, old expected files, source
lock, original handbacks or their historical statuses. No independent supplier is
admitted by this tooling. RH, C1 and the independent Step 4 supplier remain OPEN.

## Exact scope

| Scope | Roots | Independent expectation source |
| --- | ---: | --- |
| `s1` | 25 | Three unchanged S1-N2 fixtures, with ancestor freeze `69fe5e53c562881436290e76b350aaaac4eb74c7` and exact fixture bytes |
| `s2` | 10 | Seven unchanged supplemental S2 fixture files; ten new consequences, necessity/criterion and power controls |
| `gwin` | 4 | Existing Mathlib-only `GammaMeanExpected`; new Mathlib-only literal centering expectations |
| `family003-receiver` | 1 | New literal expectation for the actual `primeError_power_tail_of_seven_eighths` conditional receiver |
| `family003` | 6 | Existing external theorem/four-composition expectations, plus the same actual receiver expectation |
| `s1-original` | 8 | Exact frozen compact registry routes, including `I333.S1.SELECTED.C` |
| `s2-original` | 2 | Original S2.01/S2.02 conditional roots and their unchanged fixtures |
| `gwin-original` | 7 | All seven original GWIN candidate/expected routes and exact fixture freezes |

The receiver-only scope overlaps the six-root Family 003 scope. These are **45
unique supplementary and external/composed check roots**, not 46 new independent
results or a change to the original denominator. The three `-original` scopes
add complete closure, binder, control and alternate-check commands for the
**17 original compact roots**. The ninth mandatory S1 root, S1.03, runs separately
through the host-epoch `native/qualify.py` scope `s1-generic`, using Lean
4.33.0-rc2 and its original generic fixture. It is not ported into the compact
epoch or added to the 48-unit native denominator. S2 historical calibration is
excluded from these required original scopes. `scopes.json` records every exact
declaration, originating module, expected declaration and fixture digest; the
driver checks original routes against both frozen registries.

The central `CenteringExpected.lean` and `FamilyReceiverExpected.lean` fixtures
were authored **after** their candidates. They are supplemental literal
expectations, not historically prior freezes. The first imports only Mathlib.
The receiver fixture imports original arithmetic definitions and explicitly
retains the principal-character exception and the `5/48` tail.

## Commands and stage requirements

Run from the final sealed integration checkout. Every stock scope requires a
separate fresh compact stage with no inherited project `.olean` files. Preparation
retains the existing pinned compact source reconstruction. Use the same exact
HEAD and tree for preparation and checks, including original S1/S3 fixture ancestry.
Install/authenticate the pinned runtime and complete dependency cache before the
proof commands. Unset inherited `LEAN_PATH`; the driver rejects it so unrelated
prebuilt project objects cannot override the staged imports. It binds the actual
`lake env` compiler executable path, SHA-256 and version before and after the
proof commands. This driver does not run `lake update` or change compiler pins.

```bash
bash verification/step4-pr333/qualify_s3_direct.sh prepare /tmp/analytic-stage /tmp/analytic-prepare
python -B verification/step4-pr333/integration-20261209/analytic/qualify.py stock s1 /tmp/analytic-stage /tmp/analytic-receipts --source-receipt /tmp/analytic-prepare/s3-source.json
python -B verification/step4-pr333/integration-20261209/analytic/qualify.py closure s1 /tmp/analytic-stage /tmp/analytic-receipts
python -B verification/step4-pr333/integration-20261209/analytic/qualify.py alternate s1 /tmp/analytic-stage /tmp/analytic-receipts
```

Substitute any listed compact scope and use new stage/evidence paths for each.
Family 003 uses the original authenticated external reconstruction,
including exact upstream revisions, original patches and patched trees. Its
RellichKondrachov 4.34.1-to-4.35.0 transport is applied automatically to a separate
authenticated source tree, as described below. The receiver-only scope can be
checked without asserting the external theorem.

The stock driver compiles independent fixture dependencies and each fixture
before compiling the candidate modules. It then requires an exact named multiset
of rigid universe/type checks, a separate explicit/implicit/instance binder
signature check, one allowed-axiom report per root, and all designated controls.
A source, fixture, compiler, object or receipt change fails subsequent phases.
The output directories must be new; logs and receipts are not overwritten.

The closure phase compiles `Step4Closure.lean`, exports all type, proof/value,
structural and instance edges, verifies originating modules, resolves every
reference, rejects unused declarations and forbids old closing routes and
unapproved axioms. In particular, the GWIN audit forbids the old
`IsPolar.exists_window_sub_mul_le` anywhere in the transitive graph and requires
the retained signed-moment input, the common moment-radius theorem and actual
signed-mean proof in the new window's closure. GWIN.07 must reach the new window
and actual `S34Slack.relaxed_upper_of_selector` receiver. The graph remains
available for independent inspection.

The alternate phase requires the unchanged real Bubblewrap/checker preflight,
including its positive proof and forbidden-axiom negative. It exports the exact
expected propositions and actual proof wrappers, requires both Nanoda and stock
kernel acceptance markers in order, and preserves compressed input exports and
their hashes. A separate well-typed but forbidden `sorryAx` solution export must
be rejected for that named axiom; generic export/build failure does not qualify
the negative control. A failed sandbox preflight is a blocker, not kernel acceptance.
Only the comparator's expected challenge and explicitly invalid negative control
contain their conventional `sorry`; neither is a candidate proof or a scientific
source declaration.

Two separately prepared stock/closure executions can be compared:

```bash
python -B verification/step4-pr333/integration-20261209/analytic/qualify.py repeat /tmp/analytic-receipts /tmp/analytic-repeat-receipts /tmp/analytic-repeat.json
```

This requires distinct stage and output paths, identical source/configuration,
exact root and fixture identities, matching fresh candidate/fixture objects and
byte-identical four-channel graphs. Its result is explicitly a **fresh project
repeat**. Authenticating or independently rebuilding the dependency objects and
runtime is a separate required gate; this driver does not relabel reuse of one
cache as independent qualification. Every receipt keeps `proof_acceptance=false`
and `canonical_admission=false`.

## Controls

```bash
python -B verification/step4-pr333/integration-20261209/analytic/test_checks.py
python -O -B verification/step4-pr333/integration-20261209/analytic/test_checks.py
```

Python controls reject missing/duplicate/unexpected type and axiom reports,
forbidden axioms, wrong origins, extra/duplicate graph nodes, open edges,
unaccounted instance references and incorrect/missing closure footers. Lean
controls include a positive comparison before wrong-proposition, extra-premise
and implicit-binder rejections. Supplemental S2 additionally runs the four
authored mutations (wrong exponent, missing avoidance, moving prime, reversed
violation); original S2 runs the three applicable original-root mutations. GWIN
rejects the same-sign replacement. Family 003 rejects omission of its full
principal-character exception. A negative must reach the intended comparator
mismatch; absent imports and object files never count.

## Narrow retained-source compatibility overlay

`compatibility/CountByIntegralChi.patch` repairs the two documented
`logDeriv_mul` rewrites by exposing the definitionally equal pointwise product
with `change`. The protected repository file and original source lock remain
unchanged. All 18 public theorem headers are byte-identical in the reconstructed
postimage. The compatibility source is implemented but has **not** received a
new full-context Lean receipt merely by inclusion here.

To use it, apply it **after preparation, before any project compilation**, then
pass the newly emitted effective receipt to stock:

```bash
python -B verification/step4-pr333/integration-20261209/analytic/compatibility/apply.py /tmp/analytic-stage /tmp/analytic-prepare/s3-source.json /tmp/analytic-compatibility
python -B verification/step4-pr333/integration-20261209/analytic/qualify.py stock s2 /tmp/analytic-stage /tmp/analytic-receipts --source-receipt /tmp/analytic-compatibility/source-effective.json
```

The application checks the exact preimage Git blob `924cc5c863b9429d18c53faf2ddb99bf66010592`,
postimage `89f83e0de1709632b549775a3f67406629475327`, both SHA-256 digests, the
compact compiler/Mathlib epoch, the committed overlay manifest and the complete
stage inventory. The original receipt is preserved byte-for-byte; the effective
receipt identifies the extra overlay. Subsequent analytic phases authenticate
that link and reject any unrelated source or receipt-field change. Do not copy
this staged postimage over the protected repository source.

## External Rellich compatibility transport

`compatibility/RellichRestrict.patch` changes three proof-body arguments in the
external `RellichKondrachov.MeasureTheory.Function.LpSpace.Restrict` module:
the two `memLp_indicator_iff_restrict` applications and one
`eLpNorm_indicator_eq_eLpNorm_restrict` application now pass
`hs.nullMeasurableSet`. The pinned Mathlib API expects null-measurability, which
follows from the original measurable-set hypothesis. All five public declaration
headers and the private helper header are unchanged.

The exact repaired module compiled successfully with Lean 4.35.0 in a fresh
output directory using the existing pinned dependency cache. The original
33 source diagnostics and new narrow compiler receipt are preserved in
`compatibility/evidence`. This is a narrow stock compilation result; the reused
dependency objects were not independently authenticated and no Family 003 root,
full dependency closure or alternate kernel was accepted by this check.

The full `family003` stock command first reconstructs and authenticates the
original revision `70f85d4c1bf99c6e7d61e8be4daa6f3664d08d23`, original Lean-4.34.1
patch, and patched tree `bfcc493ea4ec5071682badfba06ea30c0f40c2eb`. It preserves
that checkout, its original upstream receipt and `family003.toml`. It applies
the three changes to a separate archive and checks the resulting tree
`a780227cda98b7cd9fd3cde2ae50677014700aab`.

[Paper job 149629182086](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48680331057/job/149629182086)
then failed in `L2Compactness/Smoothing.lean` at lines 105 and 168.
Both applications of `memLp_indicator_iff_restrict` now pass
`hKm.nullMeasurableSet`. The manifest pins the exact two replacements and
the final tree `95addedbe836dd5acd91e12237a295417a72db78`. The earlier
compiler receipt covers only `Restrict`. Compilation of `Smoothing` and
qualification of all six analytic roots remain pending.

The separate `family003-integration.toml` changes only the source directory
for this library. The stock runner records both transitions and the complete
effective module inventory in `external-compatibility.json`. Each later
phase rechecks the two source changes and the original upstream identity.
