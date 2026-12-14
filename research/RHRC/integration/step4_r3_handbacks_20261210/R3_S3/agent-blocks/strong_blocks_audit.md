# R3 S3: strong physical blocks and isotypic receiver audit

## Disposition

**Source inspection only. No new mathematical gap or deterministic source failure was identified in the strong constructor. No compilation, full dependency closure, repeat, alternate-kernel or admission result is claimed by this audit.** The root agent owns execution. This review does not justify replacing an existing proof or adding another wrapper.

Assigned source is `9f62bf89b4e86adcdfea155c2322859bed000bdd`, tree `5065d9c3573765299fa37fc03ae72edc8f6b9a4d`. All 32 source/fixture files in the accompanying `strong_blocks_source_identity.json` were byte-compared with that immutable commit. The candidate is the intended repaired source:

| Object | Identity |
| --- | --- |
| `Continuation/M43ActualBlocks.lean` | Git blob `b82b07aabe3967c9cb45dd84cb27614fe4e363ca`; SHA-256 `cac55521b2cf54f77bad49b8b8fa43965493bab8847f65a798507fd40b232275` |
| `Continuation/M35PhysicalBlocks.lean` | Git blob `dc82d3c96b9fece0c46f76ab77e33d37ee59dad3` |
| Round 2 strong fixture | Git blob `24b80a207360f09e7d4a4fd153ca6f548a2aceb0`; SHA-256 `ae51fa2f4f74a51c27290797ad14d038cf0c8c778688b646e3423885015262ee` |
| Registered comparison | `R2-01.01`, scope `s3-actual`, candidate `Data.m43_actual_blocks_candidate`, expected `Step4R2S3Expected.PhysicalBlocks.Strong`, generated fixture module `R2Expected.F007` |

The literal proposition remains

```lean
∀ {P : Parameters} (D : Data P), Nonempty D.M35PhysicalBlocks
```

The fixture imports the structure definition, not the proof module. It is explicitly a retrospective independent expectation for an existing proof body. It is neither a fresh pre-proof freeze nor a replacement for an original contract.

## Actual carrier, map and action

The physical space is literally `D.m47LiftedRows = (D.Θ 1).range`, with the inherited Petersson inner product. `m35LiftedRows`, `m35LiftMap`, and `m35LiftEquiv` are aliases of the corresponding M47 constructions. The lift equivalence uses injectivity of `iotaAtLevel 1` restricted to `D.rows`; it is not a chosen isometry between unrelated vector spaces.

The row action is the restriction of `D.principalRep (D.spaceY 0)` to the range of the actual central good projector. `m47PhysicalRep` conjugates this action through the literal theta-range equivalence. The following source lemmas bind the construction:

- `Data.m47_actual_orbit_maps` proves `D.projectedPoincare s = (D.m47RowRep s).comp (D.projectedPoincare 1)` with the original group-order scalar and seesaw inclusion intact.
- `Data.m47_principal_metric_invariant` uses `D.iota_principalRep` and the actual Petersson pairing to prove invariance; `m47_physical_unitary` transfers it to the theta-range carrier.
- `Data.m47_physical_range_covariance` identifies the same actual mapped projected-Poincare ranges as the orbit of the identity range.
- `Data.m35_physical_mean_commutes`, `m35_physical_mean_symmetric`, and `m35_physical_mean_energy` identify the self-adjoint physical group average and its exact projection-energy pairing.

These are source routes requiring qualification. Reading their imports does not establish a transitive value/type/structural/instance cut.

## Why the block witness is genuinely stronger

`M35PhysicalBlocks` records actual projection equality, actual representation action, identity, multiplication, both unitarity equations, covariance, positive irrep dimensions, irreducibility, inequivalence, matching repeated block matrices, invariant-copy masks, diagonal average and physical energy. Its coordinate norm law is the **sum of squared absolute values**, not the function-space supremum norm.

The existing constructor supplies these fields through the following genuine construction.

1. `m43_split_eigencopies` first splits the physical average into invariant scalar eigencopies. The induction removes a nonzero invariant subspace of smallest possible dimension inside an actual eigenspace. Its orthogonal residual has strictly smaller dimension and remains invariant under both the representation and the symmetric average.
2. `m43_group_copies` forms equivalence classes using `M43Equivalent`, i.e. an actual intertwining linear equivalence. Equality of dimensions or numerical eigenvalues is not the equivalence relation. Its multiplicity fibers are nonempty.
3. `m43_intertwiner_gram_scalar` proves the Gram of an intertwining equivalence is a positive scalar on an irreducible unitary copy. `m43_unitary_intertwiner` divides by its positive square root. Thus the unitary identification retains intertwining.
4. `m43Basis` transports one orthonormal basis for each representative to every equivalent copy. Distinct copies are orthogonal; the entire collected family spans the theta-range carrier.
5. `Data.m43_actual_blocks_candidate` uses that basis to form the actual matrices. It proves representation, covariance, invariant masks and diagonal energy from the physical operator rather than postulating those identities on a synthetic matrix.

`SourceIsotypicCertificate` is weaker: its type does not expose the irreducibility, inequivalence, actual representation-action, matching-block, invariant-copy and energy fields. The receiver uses the stronger fields it needs and then forgets them. Checking only `Data.m43_actual_isotypic_candidate` cannot establish qualification of the strong construction. The separate `R2-01.01` comparison is therefore essential.

Conversely, `Nonempty D.M35PhysicalBlocks` does not itself state `0 < D.rowDim`. An empty irreducible family is compatible with a zero-dimensional carrier at this structural interface. Actual row positivity is a separate supplier, explicitly required by the energy receipt. The strong witness must not be used to replace S3.09.

## Exact trace normalization and weighted strict tail

Let `d = D.rowDim`, `c = finrank ℂ D.Column`, let `d_b` be an irreducible dimension, and write `theta_bi` for the eigenvalue of the physical **average** on multiplicity copy `(b,i)`. With `J_bi` the actual copy mask, `m35_copy_trace` proves

\[
\operatorname{tr}(J_{bi}Q_1)=d_b\theta_{bi}.
\]

The isotypic receiver defines `ls b i := (B.d b : ℝ) * B.theta b i`. Accordingly, the certificate's `λ_bi` is the unnormalized partial trace, and the eigenvalue of the average is `λ_bi / d_b`. There is no missing factor of `d_b` in the present source.

The trace proof uses cyclicity and the actual invariant-copy law `U_sᴴ J_bi U_s = J_bi` to show the copy trace of every conjugate `Q_s` equals its trace at `Q_1`. Averaging preserves that trace. The diagonal form then yields `d_b * theta_bi`. This argument does not assume the desired tail inequality.

`M35LiftedEnergyReceipt` retains the high-space dimension

\[
\dim H\ge (1-81/b^4)d
\]

and the energy coefficient `(99/200)(c/d)`. The preceding physical metric transfer uses the actual lower/upper norm constants `(198/199)t` and `(200/199)t`; their ratio is `99/100`, so the original half coefficient `c/(2d)` becomes exactly `(99/200)c/d`.

The strict-low threshold is `mu = c/(4d)`. Actual dimension positivity gives the strict gap

\[
\frac{99}{200}\frac cd-\frac14\frac cd=\frac{49}{200}\frac cd>0.
\]

`m35_diagonal_tail` constructs the subspace supported on coordinates with eigenvalue **strictly below** `mu`. The high and low Rayleigh subspaces intersect trivially, giving

\[
\#\{j:\theta_j<\mu\}+\dim H\le d.
\]

The receiver consequently obtains the stronger intermediate bound `#bad ≤ 81d/b⁴`. `m35_repeated_count` changes coordinates through the full sigma equivalence and proves the exact weighted identity

\[
\#\{j:\theta_j<\mu\}
=\sum_b d_b\,\#\{i:\theta_{bi}<\mu\}.
\]

Since every `d_b` is strictly positive, `m35_threshold_equiv` preserves the strict comparison under multiplication:

\[
\theta_{bi}<\frac{c}{4d}
\quad\Longleftrightarrow\quad
\lambda_{bi}<\frac{d_b c}{4d}.
\]

Finally, `m35_quartic_to_quadratic` uses `b ≥ 1000` to pay `81d/b⁴ ≤ 2d/b²`. Equality at the cutoff remains outside the bad set. The count is dimension-weighted multiplicity, not a count of distinct eigenvalues. All these proof bodies already existed before this review; none is a new R3 theorem.

## Historical errors versus present status

The historical repair report was fetched directly from [PR comment 7567976644](https://github.com/HMarcusWH/zeta-23-lean/pull/333#issuecomment-7567976644). Its complete response is retained in `historical_m43_repair_comment.json`. The report identifies [stock job 148553153771](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/48373862315/job/148553153771) and the old source blob `81d76d67a130ea2116fd312397ee4d3c64d507ba`, SHA-256 `aebf214d00e978f63d39906891f257a2521ba1b49658c6d086dd85a963e991c8`.

| Old-blob diagnostic | Preserved current repair |
| --- | --- |
| Line 92: deterministic 20k typeclass heartbeat exhaustion resolving `AddCommGroup D.ramifiedColumns` | Scoped `synthInstance.maxHeartbeats 200000` plus the explicit known module additive group instance in `actual_projection` |
| Line 121: local-basis rewrite with semireducible `m43Dim` index mismatch | Explicit `OrthonormalBasis (Fin (m43Dim B b)) ...` type and direct composition of the two matrix-entry equalities |
| Line 157: unresolved positive diagonal-case inverse-index transport | `congrArg` applied to `idx.symm_apply_apply` |

The earlier DecidableEq transport at current lines 109–115 and the explicit `instDecidableEqFin` for the diagonal branch at line 159 are also retained. The source diff was inspected. The historical raw job logs were not rerun or independently reconstructed by this auditor, and these old-blob diagnostics must not be reported as failures of the present repaired blob.

No new source failure was observed by this audit. The unresolved qualification proposition is exactly the strong literal expectation above. After that gate, the separate actual lifted-energy and isotypic-supplier chains still need their own checks:

```text
Data.m35_actual_rows_metric_candidate
Data.m42_actual_petersson_half_candidate
  -> Data.m35_actual_lifted_energy
  -> Data.m43_isotypic_of_lifted_energy
  -> Data.m43_actual_isotypic_candidate
```

The first arrow retains the actual Petersson half receipt; the strong block theorem alone supplies neither that energy estimate nor the tail. The direct M47 covariance root supplies neither the strong block witness nor the weighted tail.

## Handoff boundary

Reuse the registered `s3-actual` fixture and qualifier after the required `s3-kernel-rank` gate; do not generate another retrospective expectation. Preserve both the old-blob failure identity and the repaired source identity. The existing actual math is represented by proof bodies; exact-source execution is still required to determine whether there is a new formal defect. No claimed source defect or missing mathematical axiom was invented to justify a patch.

This audit changed no repository source, fixture, source lock, registry, workflow or seal. `proof_acceptance=false`; `independent_supplier_admitted=false`; all original claim holds remain in force. The retained arithmetic source keeps the Alpöge / Claude / Anthropic attribution and Apache-2.0 provenance at `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`.
