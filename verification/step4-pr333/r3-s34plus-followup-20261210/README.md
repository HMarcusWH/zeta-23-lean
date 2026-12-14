# R3-03 follow-up — actual affordable marked endpoint

This is an isolated source proposal on the exact R3 dependency union
`40b7ecf1fb6d68b73aa62d07f8209ad5d70ac10c`, tree
`ef9d90ab455441d4be13275f0f0bc84ef43abfb9`. It follows the original R3-03
source `fd74c56f6ba3dc0b8279d1cf2ad1465ebcf3015a` and retains the exact
R3-01, R3-02 and R3-04 histories as research dependencies.

**All eight new roots are `CANDIDATE_UNCOMPILED`.** The mathematical
affordability argument has been reviewed on paper relative to the retained
B051/B052 inputs. Neither those inputs nor these candidates are independently
qualified by this proposal. `proof_acceptance=false` and
`independent_supplier_admitted=false`. Original 186/136/5 scope and claims
remain unchanged; this proposal is not an amendment to a frozen registry.

## The actual arithmetic advance

Write `L=D.logB`, `A=D.a`, `X=D.x`, `f=D.f`, and `c=dim_C D.Column`.
The literal marked-fiber sum at `j=D.jetCeil p` satisfies

```text
C_Lambda(j)
  <= (Af/p) * (128L + 2m^2 f/X^14 + mp/(A X^14) + mp X^40/A) * c
  <= (129/L) * loss(p) * c.
```

The proof uses the actual disjoint marked fibers, `sum markExponent <= Af`,
`card Lambda <= f`, `j <= 2mfA/p+1`, and the actual admissible-data bounds
`m^2 f <= X^14` and `mp X^40 <= A`. It consumes R3-02's
`m48_marked_intermediate_family_matrix` at its endpoint, where the residual
power is one. The resulting non-diagonal matrix has

```text
det B divides p^(ell * card t),
ell <= (129/L) * loss(p) * c.
```

Its real price is `(129/L)*loss(p)*c*card(t)*log(p)`, fixed before every
place and full mark. At a fixed place one matrix clears every permitted
multifold twist. Since `allowedLoss(p)=3*loss(p)` at a nonsplit prime, this
cost is `43/L` times the original allowed prime charge. The scale bound
`L >= 64` suffices to make it affordable.

The global construction pays the level Fourier term once, sums only the
other exceptional primes, and retains the identity-matrix branches elsewhere.
The original count and allowed-loss sum give the literal bound

```text
delta <= card(t)*c*budget <= 5*rowDim*log(1+b^2)*budget.
```

No additional `n*log(d)` allowance is spent. The same chosen rows retain
the sharp `-2*n*log(d)` covolume gain at every complex embedding.

## One original family at the requested rank

`OriginalTargetPrefix.lean` exposes the pointwise norm estimate on the
canonical `IsShort(exp budget)` carrier and fixes one positive rational scale,
one original translate set, and one finite short column basis. It restricts
the existing tagged independent row basis to
`ceil((1-4/b^2)*rowDim)` using an injective index map. It adds no positivity
premise and rederives covolume from the pointwise bounds on the retained rows.
No new generic greedy-selection theorem is introduced.

`SelectedEndpointSupply.lean` applies the actual endpoint matrix to this
same family and supplies candidates for the literal `M48SelectedIndexSupply`
and `ExactShort` types. The non-diagonal theorem works for every eligible
caller family, so it also applies to an exact-target subfamily of the fixed
short-core multiplier pool studied in the accompanying paper analysis.

## Eight proposed roots and independent expectations

| Module | Public proposed roots | Pre-body fixture commit |
| --- | --- | --- |
| `MarkedEndpointPrice` | `Data.m48_marked_endpoint_raw_cost_le`, `Data.m48_marked_endpoint_local_matrix` | `add1d42e063c504ed50c2ae91313f5759a92515a` |
| `OriginalTargetPrefix` | `original_short_norm`, `fixed_original_target_prefix`, `original_target_prefix_exists` | `a3fd5ec131e55460bbeb30cff2b484668a67bdbe` |
| `SelectedEndpointSupply` | `selected_endpoint_target`, `selected_endpoint_index_supply`, `selected_endpoint_exact_short` | `b63f79969850e710e643470197e622c661fe8b88` |

The latter six short names are in
`Zeta23Arithmetic.Research.Step4Compression.S34Plus`.
All three expectation files were committed as closed literal `Prop`
definitions before their new proof bodies. None imports its candidate.
The manifest binds every source and expectation by SHA-256 and Git blob.

Generate the independent proposed consumers outside this checkout:

```bash
python3 -B verification/step4-pr333/r3-s34plus-followup-20261210/generate_proposed_consumers.py \
  --repo . --out /tmp/r3-s34plus-followup-proposed-consumers
```

This reuses the unchanged existing exact-type/universe/binder serializer and
its controls. Successful generation is source packaging only, not Lean
elaboration or central qualification. The original 61-root R2 registry and
its validator are not extended or weakened.

## Actual shallow-rank investigation

The separate paper notes combine R3-04's actual translate-invariant source
preimage with R3-01's projected-map rank estimate. For a bounded shallow span
`U` and the common actual kernel `K0`, the exact per-translate deficit is
`dim(V/(U+K0))`, and the joint deficit is at most that quantity times `card t`.
The stronger original translate construction gives the exact integer slack
`floor(4*rowDim/b^2)-floor(104*rowDim/b^4)` above the target.

A concrete short core has logarithmic height at most `budget/2`. The fixed
integer-multiplier pool inside the original carrier has an exact shallow-span
description through the actual column depth products and bounded divisors.
Its optimized diagonal depth distribution remains unbounded by an affordable
total. The uniform-depth fallback still exceeds the cap at the retained
served fixture. That failure concerns this sufficient diagonal certificate,
not the minimum local-matrix index. The endpoint construction above provides
the affordable alternative requested by the follow-up.

## Retained dependencies and qualification

The new comparison does not call
`Data.IsMarked.hasType_prod_markOperator_pow` or
`Data.exists_indexDvd_Bmu_divisible`. It does retain the attributed primitive
single-mark `HasType` estimate, generic `HasType.prod`, actual marked physical
integrality, and `IndexDvd.sup` through R3-02. It is not an independent
reconstruction of B051/B052, nor a proof of exact physical invariant factors.
Full type/value/structural/instance dependency exclusion remains unexecuted.

Target qualification epoch is Lean 4.35.0
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`; permitted axioms remain
`propext`, `Classical.choice`, and `Quot.sound`.
The available stage lacks required project objects and several needed
Mathlib objects. The raw repository pin differs from that compact epoch;
no pins or shared caches were changed. No follow-up Lean or CI jobs were run.
Independent fixture elaboration, candidate compilation, exact-type checks,
axiom and closure audits, fresh kernel/repeat, independent dependency rebuild,
and alternate checker remain open.

Upstream attribution: Alpöge / Claude / Anthropic,
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.
RH, C1 and the independently admitted Step-4 supplier remain OPEN.
