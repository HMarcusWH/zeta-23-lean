# R3-02 follow-up: actual physical quotient determinant certificate

**10 December 2026. Seven proposed supplemental roots; zero newly qualified
roots and zero original units discharged.**

The independent literal fixtures were frozen in
`2e26ddff801870ba36966f375a496456e6d1a59f`, before candidate source commit
`80b8ff29de20936680e51607e7816faeb2346f43`. This isolated successor starts from
the previous R3-02 delivery `44964256cab43caaa705f900a0ddccfbbb4cb162`, itself
based on the assigned `9f62bf89b4e86adcdfea155c2322859bed000bdd`.

## Quantitative result and retained origin

For the actual locally integral ramified source M, the actual maps
`f_s = q • projectedPoincare s`, and the target N intersecting physical
integrality over all permitted twists, the retained full marked type gives

```
exists l <= allowedLoss(p) * dim_C(Column),
  IndexDvd (span_O (N union union_{s in t} f_s(M))) N p^(l*|t|).
```

This is the actual quotient determinant bound, using the full B051/B052
`hasType_prod_markOperator_pow` witness, its comap through the ramified
inclusion, R2 actual physical integrality, and `IndexDvd.sup`. It does not
require a ramified retraction, a DVR, a physical rank substitution, a rowwise
diagonal matrix, or a numerical estimate of the additional physical kernel.
One matrix works for every permitted twist at the fixed place.

At a nonsplit prime `allowedLoss(p) = 3*loss(p)`. The existing global sum
already includes that factor three and the level-prime charge. Therefore the
prime charge, fixed before places and twists, is bounded by

```
|t| * dim_C(Column) * allowedLoss(p) * log(p),
```

with zero on the existing zero-cost branches. Its sum is at most
`|t| * dim_C(Column) * budget`. The original selected-prefix count gives the
exact original cap, preserving the same q, t, rows and ordinary covolume.

The broad hybrid index conclusion already exists in retained source. The
new proof exposes the lower-level marked quotient certificate and its
simultaneous-twist strengthening without directly invoking
`exists_indexDvd_Bmu_divisible` or `hybrid_short_index`. This is a retained
arithmetic dependency cut, not an independent B051/B052 reconstruction.
A transitive value/type/structural/instance exclusion audit remains unrun.

The literal global result is consumed by the existing target as follows:

```lean
-- Prospective consumer; not compiled in this delivery.
have h := m48_selected_marked_quotient_index D w
exact m48_exact_short_of_selected_index D w h.1 h.2
```

This is a retained-input application of `ExactShort`. It does not change the
independent supplier contract or admit an original unit.

## Actual lift and coordinate boundary

The actual physical lift is `m47LiftMap = (Theta 1).rangeRestrict`.
Every actual `Theta twist` is injective by `iotaAtLevel_injective` and the
row subtype. The projected map and the joint sum map may have kernels.
Their kernels and complex image ranks are preserved by the physical lift.

For `e = m47LiftEquiv.trans (m43Coord basis)`, the local coordinate target is
`Nc = (Theta twist comp e.symm)^-1(integralForms)`, exactly `e(N)`. The
quotient and every clearing coefficient matrix transport unchanged. No
identification with the standard valuation-ring coordinate lattice is made.
All-embedding norm/covolume statements remain statements about the original
Theta forms; orthonormal coordinates alone do not prove an all-embedding
Euclidean metric identity.

The proposed R3-01 rank lower bound and positive rank are explicit premises
of the indexed nonzero-entry adapter. Rank is not used to infer affordability.

## Roots and peers

`PROPOSED_SUPPLEMENTAL_ROOTS.json` binds all seven root names, candidate and
fixture hashes, literal expectations, origin policy and unrun gates. It is
a proposal for central review; the existing fixed 61-root Round 2 registry
and driver, source seals and original contracts are unchanged.

The R3-01, R3-04 and R3-03 handbacks were authenticated at their delivered
heads and treated as proposed interfaces. Their new roots remain uncompiled.
R3-04 equality of single-translate preimages does not remove the finite
translate price. The joint physical kernel retains cross-translate
cancellation. R3-03 may consume the direct selected index at its existing
receiver; its two-tier rowwise criterion and paper multilevel formula are
not asserted proved for an actual depth profile here.

## Served datum and qualification

For every admissible datum at the served parameters,

```
allowedLoss(535919)*log(535919)
  = [3*log(535919)/(535919*logB)] * budget.
```

At `logB >= 64`, the coefficient is below `1.154e-6`. An exact rational
exponential-series check is delivered separately, with normal and optimized
Python executions. It is an arithmetic diagnostic, not Lean qualification.
No fully materialized admissible Data, selected row family or finite exact
matrix model was supplied, so no actual surviving depth profile was computed.

All seven declarations remain **CANDIDATE_UNCOMPILED**. The compatible runtime
and generic Mathlib cache do not supply the actual project parent objects,
including `M48PhysicalIndexTransfer`, `LocalStatement`, `ModuleIndex`, and
`M48SelectedPrefix`. The unchanged compact source preparation also retains
its recorded historical-blob blocker. No broad cache build, duplicate CI or
proof gate bypass was performed. Fixture/candidate compilation, rigid type
and binder/universe checks, actual axioms, closure, fresh kernel, repeat,
independent rebuild and alternate checker remain unrun.

Retained attribution: Alpöge / Claude / Anthropic, `lsernau/grh-lean`
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0.

`proof_acceptance=false`; `independent_supplier_admitted=false`.
`RH_OPEN / C1_OPEN / STEP4_INDEPENDENT_SUPPLIER_OPEN` are unchanged.
