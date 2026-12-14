# Native continuation verification

This versioned profile continues the exact native source seal
`96555f1f47974e1844dbc74b44d289c1f386f297`. It preserves the first profile's eight
modules, four independent consumers, all 44 registered roots, complete registry,
and historical evidence. The first registry is never refreshed in place.

A successful result is `LOCAL_OR_CI_NATIVE_CONTINUATION_ONLY`. It means the
separately frozen continuation modules and independent consumers compiled on the
recorded host and every registered root passed the explicit standard-axiom gate.
Public cached dependency objects are allowed. The profile does not perform two
dependency rebuilds, alternate-kernel checking, source-epoch admission, canonical
admission, or whole-work-package acceptance. `proof_acceptance` stays false and
`closed_work_packages` stays empty.

## Independent registry

The candidate authors do not generate expected statements. The integration
reviewer freezes their source hashes and the independent literal consumers in
`CONTINUATION_REGISTRY.json`, after checking mathematical correspondence. The
runner validates but never writes or refreshes this registry. Every registered
module and consumer must have at least one root. Every project import must be
registered, and the import graph must be acyclic.

The registry uses schema `ROUND8_NATIVE_CONTINUATION_REGISTRY_V1`, unchanged Lean
`leanprover/lean4:v4.33.0-rc2`, unchanged Mathlib
`51e6992efd06126df61a496bebf8f49482a4e129`, and this exact `preserved_scope`:

```json
{
  "source_seal": "96555f1f47974e1844dbc74b44d289c1f386f297",
  "registry": "verification/round8-native-20261214/FOUNDATIONS_REGISTRY.json",
  "registry_sha256": "a28f504fc6792b5fd359bfc654678490eb5fd484c3894c89df95ee9e285a5315",
  "modules": 8,
  "fixtures": 4,
  "roots": 44
}
```

The old module, fixture, and root rows are retained verbatim and in their original
order. Reviewed continuation rows follow them. Allowed candidate paths are
explicitly enumerated in `verify_continuation.py`; an unimplemented path in that
review profile is not a registered theorem and earns no result.

## Gates

The versioned driver retains the reviewed first-profile guards: exact baseline
and host configuration, unchanged runtime/dependency helper sources, clean pinned
dependency Git trees, copied byte-identical candidate and consumer source,
placeholder/metaprogramming rejection, new isolated stages, actual compiler exit
codes and object hashes, a complete axiom report, three preserved semantic negative controls plus up to six continuation-specific
controls at their intended theorem application, and post-run source rechecks. Historical
source support is additionally checked against the exact preserved seal.

The continuation controls reject finite-interval substitution for complete energy,
zero instead of the derivative at the removable Mellin pole, an inflated
actual-zero energy exponent, a doubled Plancherel normalization, reversed
noncommutative window factors, and a nonzero nonconstant shared label. Each is
required whenever its source module is registered, and its actual theorem root
must be registered. The denominator is recorded explicitly; setup failures never
count as mathematical rejections. The window-order control has a paired positive
control using the identical local irreducibility hint and correct factor order;
that positive theorem application must compile first.

Only `propext`, `Classical.choice`, and `Quot.sound` are accepted in registered
axiom reports. A compiler error, timeout, malformed/missing/duplicate axiom report,
changed source, or invalid negative control produces FAIL with retained logs.

The source authority `step4_native_continuation_scope.py` is a separate additive
review. It validates the complete old source seal, permits exactly reviewed new
paths plus deterministic dispatcher/classification postimages, and requires a
single-parent authored commit followed by a policy-and-validator-pin-only seal.
The old source policy, old validator, old fixtures, old native modules, uploaded
specification, historical registries and inherited proof sources are immutable.
Only already-reviewed canonical products may change in a later generated commit.
This source authority also leaves all proof/admission claims false.

## Fresh compilation

Run the rejection controls under both interpreters:

```bash
python3 -B verification/round8-native-continuation-20261214/test_continuation.py
python3 -O -B verification/round8-native-continuation-20261214/test_continuation.py
python3 -B -m unittest research.RHRC.integration.documentation_combined.test_step4_native_continuation_scope
python3 -O -B -m unittest research.RHRC.integration.documentation_combined.test_step4_native_continuation_scope
```

Use new absolute stage and evidence directories outside the source checkout:

```bash
python3 -B verification/round8-native-continuation-20261214/verify_continuation.py prepare \
  --repo . \
  --registry verification/round8-native-continuation-20261214/CONTINUATION_REGISTRY.json \
  --baseline 96555f1f47974e1844dbc74b44d289c1f386f297 \
  --stage /tmp/round8-continuation-stage --out /tmp/round8-continuation-evidence \
  --require-clean

bash verification/step4-pr333/integration-20261209/bootstrap_runtime.sh host \
  /tmp/round8-runtime /tmp/round8-runtime-evidence

python3 -B verification/round8-native-continuation-20261214/verify_continuation.py run \
  --baseline 96555f1f47974e1844dbc74b44d289c1f386f297 \
  --stage /tmp/round8-continuation-stage --out /tmp/round8-continuation-evidence \
  --runtime-root /tmp/round8-runtime/lean-4.33.0-rc2-linux \
  --runtime-receipt /tmp/round8-runtime-evidence/authentication/runtime-receipt.json \
  --require-clean --require-runtime-auth --fetch-dependencies --fetch-cache
```

Local development may use `--source-root /ABSOLUTE/OVERLAY` and the existing exact
source checkouts through `--dependency-root /ABSOLUTE/PACKAGES`. Such results are
explicitly `HASH_BOUND_LOCAL_SOURCE_ONLY`. A clean exact-head rerun is a separate
step, not inferred from an overlay run. CI uses a full committed checkout,
read-only GitHub permissions, fixed action commits, authenticated runtime bytes,
and retains evidence even on failure. It does not merge or publish a change.
