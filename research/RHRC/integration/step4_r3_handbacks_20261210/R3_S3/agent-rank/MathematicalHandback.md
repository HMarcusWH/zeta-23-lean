# R3 S3 actual-map rank and direct-coverage audit

## Status and source identity

**New candidate: CANDIDATE_UNCOMPILED. No qualification or proof-acceptance claim.**

The assigned source base is `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
The independent literal actual-map fixture was committed before this candidate
in `e7d644a733554b784d97940821125b3f6a0f6efb`, whose parent is the assigned
base. Its source is
`verification/step4-pr333/r3-s3-20261210/expected/ActualMapRankExpected.lean`.
The expectation definitions are `R3S3Expected.ActualMapRank.RankLower`,
`PositiveRank`, and `NonzeroMap` at lines 13, 18, and 22 respectively.

The new source is `M47ActualMapRank.lean` in this directory. The exact
message-preserved candidate was saved after the executor reconnected. No
shared checkout source, package, cache, or fixture was changed by this agent.
No Lean process was launched by this agent for this follow-up. The initial
attempt to save while the executor failed produced no file; the later save
succeeded. Source hashes are recorded separately.

All repository source files used below were read and byte-compared against
their immutable assigned-base Git blobs. They matched. The four Mathlib files
used for API checking were byte-compared against the mandated compact Mathlib
commit `56a005855ea17e0b0958f73ec801ae140b0a1679`; they matched too.
`SourceIdentity.json` records those comparisons and hashes.

### Epoch boundary

The required compact verification epoch is Lean 4.35.0, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. This is explicit in
`verification/step4-pr333/r2-integration-20261210/PROBES.md:60` and
`qualify.py:201`; the locked compact manifest is
`verification/step4-pr333/s4q-review-20261209/evidence/source-stage/lake-manifest.json:10`.
The root repository's host manifest uses a distinct epoch with Mathlib
`51e6992efd06126df61a496bebf8f49482a4e129`. These API/source checks do not
transfer to that host epoch. No pin was changed. No compiler executable or
compiled object was authenticated by this agent in this follow-up.

## New mathematical result

For every actual translate `s : D.G`, the proposed result is

\[
\left(1-\frac{5001}{1000}(D.b^4)^{-1}\right)
  \dim_{\mathbb C}D.\mathrm{Column}
\;\leq\;
\dim_{\mathbb C}\operatorname{range}(D.\mathrm{projectedPoincare}\;s).
\]

Since the actual column space is nontrivial and `D.b >= 1000`, every such
range has positive dimension and every literal map is nonzero. The three
public declarations are:

| Declaration | Candidate line | Literal output |
| --- | ---: | --- |
| `Data.m47_actual_projected_rank_lower_candidate` | 162 | Rank proportion of the actual ramified map |
| `Data.m47_actual_projected_rank_pos_candidate` | 197 | Positive natural-number rank of that actual range |
| `Data.m47_actual_projected_ne_zero_candidate` | 214 | `D.projectedPoincare s ≠ 0` |

The intended integration module is
`Zeta23Arithmetic.Research.Step4Compression.Continuation.M47ActualMapRank`.
That origin is proposed; there is no compiled-origin receipt for the file.

### Why this strengthens the existing argument

`Continuation/M47ActualRowRank.lean:36` already obtains a bound on the image
of the good normalized frame. At lines 41-44, it deliberately weakens that
image rank to the rank of the whole good projector. The existing actual
result at line 53 consequently bounds `D.rowDim`. It does not retain the
rank of a particular actual Poincare map.

The new candidate keeps the stronger image rank, removes the nonzero
normalizing scalar, transports through the actual column equivalence and
central translates, and then pays the existing exact ramification loss.
It is a new source-faithful rank strengthening rather than another name for
the existing row-positivity theorem. The private helpers are at candidate
lines 39, 87, and 122.

## Derivation with retained assumptions

Set `c = finrank ℂ D.Column` and `ε = (D.b ^ 4)⁻¹`. Let `Q` be
`D.filling_fits.poincareMap.1`, let `ρ` be the original principal-level
representation, and let `R = ρ.asAlgebraHom D.e₀`.

### F1 and F2 retain good image rank

`Filling.Fits.m21_normalized_gram` at
`Continuation/M21PreSpreadCandidates.lean:24` returns a real scalar `t ≠ 0`,
the actual normalized pairing for `A = t • Q`, and

\[
G=\sum_i\|(A^*A-1)e_i\|\leq\varepsilon c.
\]

The hypotheses retained here are the actual invariant Petersson pairing,
the literal amplitude identity, the positive chosen-level measure, the
admissibility bounds, and the original normalization. The proof at lines
47-58 splits the identity Bessel contribution from its complement; it does
not invoke the old spread conclusion.

`Filling.Fits.m21_bad_mass` at the same file's line 91 uses the actual local
central good projectors and local bad-share bound. It gives

\[
L=\sum_i\|(1-R)Ae_i\|^2\leq4\varepsilon c.
\]

Its two central bad contributions retain the nonnegative overlap term with
the correct subtraction sign, as visible at lines 131-148.

`m47_good_image_rank` at `Continuation/M47FrameRank.lean:95` gives
`c - G - L <= rank (R ∘ A)`. The underlying kernel argument uses
`m42_orthonormal_diag_charge` at line 69 and `m47_family_mass_le` at line 84,
then rank-nullity. It does not divide by a possibly zero rank. The generic
image theorem does not require `R` to be self-adjoint or idempotent.
Thus `rank (R ∘ A) >= (1 - 5 ε)c`.

The scalar `t` is a nonzero real scalar, not a secretly assumed positive
complex scalar. The candidate explicitly casts it to a nonzero complex
scalar and proves
`R ∘ₗ A = (t : ℂ) • (R ∘ₗ Q)` before applying `LinearMap.range_smul`.

### Actual coordinates, actual rows, and actual translates

The original definition is
`D.poincare = D.filling_fits.poincareMap.1 ∘ₗ D.columnCoords` at
`New/Filling/FillingTheorem.lean:21`.
The actual linear equivalence `D.columnCoords` is defined at
`New/Seesaw/BesselGeneric.lean:35`. Its surjectivity makes the range of
`R ∘ₗ D.poincare` equal to the range of `R ∘ₗ Q`. The generic-to-actual
group-algebra reindex is the original source join, as in
`Continuation/M47ActualRowRank.lean:58` and its definition-only rewrite
at lines 65-69. The candidate retains that literal reindex.

The actual row space is the range of the original good projector:
`New/Trace/GoodIdempotent.lean:123` defines `goodForms`, and line 126 defines
`rows` using the original `spaceY 0`. Its dimension is `rowDim` at line 129.
There is no new coordinate-metric row carrier in the candidate.

`D.goodProjTranslate s` includes the group-order scalar, exactly as defined
at `New/Seesaw/BesselGeneric.lean:40`. Put `κ = (Nat.card D.G : ℂ)` and
`B = D.goodProjTranslate s ∘ₗ D.poincare`. The candidate proves the map
identity in the original ambient form space:

\[
\operatorname{rows.subtype}\circ B
 =\kappa\,\rho(s)\circ R\circ D.\mathrm{poincare}.
\]

Centrality is the actual `D.isCentralProj_e₀` theorem
(`New/Trace/GoodIdempotent.lean:174`). The same commute orientation is
visible in `Continuation/M47PhysicalOrbitCore.lean:32` and
`Continuation/M42FillingTrace.lean:74`; the candidate uses the algebraic
commute proof directly, not either physical or trace theorem value.

The group order is nonzero because `D.G` is a finite nonempty group. The
principal representation is bijective at every group element. The proof
maps the unshifted range by the corresponding linear equivalence and uses
`Submodule.finrank_map_subtype_eq` for the actual row inclusion. It obtains
`rank B >= (1 - 5 ε)c` for every `s`.

### Actual F4 ramification loss

`Data.scaledInclusion` at `New/Endgame/ShortAndEnough.lean:124` is the actual
ramified-column inclusion multiplied by the nonzero scalar chosen from
`D.seesaw`. The literal projected map at line 128 is

`D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ D.scaledInclusion`.

`m24_actual_ramified_range` at `Continuation/M24SourceRankTransport.lean:49`
retains that nonzero scalar and identifies the range with the original
ramifying-operator range. It does not require the ramifying operator to
be self-adjoint or orthogonal.

`m24_actual_gain_of_comap` at line 60 uses
`D.ramifyingOp_finrank_comap_and_short` from
`New/Columns/ChainValuation.lean:244`. Specializing its actual quotient
rank estimate to the zero row subspace, and using rank-nullity for `B`, gives

\[
\operatorname{rank}(D.\mathrm{projectedPoincare}\;s)
 \geq \operatorname{rank}(B)-D.f(D.N-1)^{-1}c.
\]

The original data bounds give `D.b >= 1000`, `D.f <= D.b/1000`, and
`D.b^9 <= D.N - 1`. The existing `m24_ramification_scalar` at line 86 gives
the upper bound `c/(1000*D.b^4)` for the loss. Combining the inequalities
produces the coefficient `5 + 1/1000 = 5001/1000` without a new Young
inequality or a selected-rank argument.

### Positivity has no row-positive premise

The actual column space is nontrivial through the equivalence
`D.columnCoords`. The source coordinate equivalence is at
`New/Filling/ColumnCoords.lean:59`. `Filling.Classes` is explicitly
nonempty at `New/Filling/Setup.lean:107`; `BesselCoord` is the product of
the nonempty Bessel-system index types from `Setup.lean:103` and
`BesselSystem.lean:110`. This is the same independent column-positive
source used by `M47ActualRowRank.lean:72`.

Since `D.b^4 > 5001/1000`, the new rank lower bound is strictly positive.
A zero linear map has bottom range and zero rank, yielding the last root.

## Audit of existing F3/F4 and direct enough

No missing F3 or F4 inequality was identified in the assigned source.

`Filling.Fits.m21_normalized_energy` at
`Continuation/M21PreSpreadCandidates.lean:63` proves the literal
positive-type energy bound with coefficient `1 + 9/b^4`, invoking
`Filling.sum_le_of_positive_type` at line 85. The actual row mass upper
bound is `Data.finrank_rows_le_mass` in `New/Filling/RowDimension.lean:23`.
Its proof uses good-form dimension, total form dimension, and the mass
formula, not old row positivity.

`Filling.Fits.m42_unramified_trace` at
`Continuation/M42FillingTrace.lean:28` joins F1, F2, F3, row mass, and
**generic** `Filling.Fits.m21_positive_range` (line 59). A required-origin
policy should require that generic positivity declaration for this path;
requiring `Data.m21_rowdim_pos_candidate` would name the wrong declaration.
The trace calculation retains the `19 ε` centered term.

`Data.m42_actual_range_loss` at `Continuation/M42ActualTrace.lean:85`
already joins the exact F4 loss to the literal ramified ranges.
`Data.m42_actual_trace_candidate` at line 120 retains the single charge
with coefficient `1001/1000`. These are existing source bodies, not
additional unproved hypotheses introduced by this audit.

`Data.m47_actual_distinct_gain_candidate` at
`Continuation/M47DirectEnough.lean:68` obtains the actual 102-defect gain;
line 79 weakens it to the existing 103-defect receiver. The actual row ratio
at line 93 comes from M47 row rank. `Data.m47_exact_enough_candidate` at
line 113 supplies the original exact enough-forms contract via
`m23_exact_enough_of_paid_gain`; its positivity is the existing M47 actual
row-positive root. The full supplier is
`Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_direct_enough_supplier_candidate`
at line 121.

The direct spectral source uses the actual ramifying map and the real
column/row carriers at `Continuation/M47DirectSpectral.lean:259`. It
calls the actual half-spectrum bound and constructs coordinates in the
actual Petersson row space. Its full supplier is
`Zeta23Arithmetic.Research.Step4Compression.Continuation.m47_direct_spectral_supplier_candidate`
at line 271. These observations do not authenticate compiled types or
dependency closure.

For S3.08, the original wrapper is
`Zeta23Arithmetic.Research.Step4Compression.S3.data_projected_covariance`
at `S3/SourceMatch.lean:18`, with body `D.m47_actual_covariance_candidate`
at line 26. The helper is `Data.m47_actual_covariance_candidate` in
`Continuation/M47CovarianceReceipt.lean:107`.

## Forbidden old route and proposed new dependency policy

The old route is visible at `New/Filling/FillingTheorem.lean:53`:
`Data.finrank_rows_ne_zero` uses `Data.ramifiedColumns_fill_rows` (line 30),
which calls `Filling.Fits.exists_translate_finrank_comap_le` from
`New/Filling/Moments.lean:309`. All three theorem values are forbidden for
the independent row-positive and new actual-map roots.

The new root's intended value path uses F1/F2, generic kernel/image rank,
the original coordinate and scalar transports, and actual F4. It does not
need F3, row mass, existing row-positive theorems, trace or coverage
suppliers, enough forms, physical theta metrics, or terminal values.
The exact proposed origin/exclusion map is in `IntendedDependencyPolicy.json`.
That file is a review proposal, not an accepted auditor configuration.

Imports include older source files. A text scan or import-list scan cannot
certify independence. Full recursive declaration-type/value closure,
authenticated origins, axiom checks, exact frozen expected types, and the
appropriate downstream terminal checks remain required.

## Read-only API and transport checks

The following APIs were checked against immutable compact Mathlib source:

| API | Source anchor | Relevant signature/orientation |
| --- | --- | --- |
| `Representation.apply_bijective` | `Mathlib/RepresentationTheory/Basic.lean:105` | `Function.Bijective (ρ g)` |
| `Representation.asAlgebraHom_of` | Same file, line 130 | The algebra action of `of k G g` equals `ρ g` |
| `RCLike.real_smul_eq_coe_smul` | `Mathlib/Analysis/RCLike/Basic.lean:111` | Real scalar action equals action of its complex cast |
| `LinearMap.range_comp` | `Mathlib/Algebra/Module/Submodule/Range.lean:82` | `range (g.comp f) = map g (range f)`; explicit arguments are `f`, then `g` |
| `LinearMap.range_eq_bot` | Same file, line 192 | `range f = ⊥ ↔ f = 0` |
| `LinearMap.range_smul` | Same file, line 282 | Nonzero scalar multiplication preserves range; arguments are map, scalar, nonzero proof |
| `LinearEquiv.finrank_map_eq` | `Mathlib/LinearAlgebra/Dimension/Finrank.lean:120` | The image of a submodule under an equivalence has its original rank |
| `Submodule.finrank_map_subtype_eq` | Same file, line 131 | Mapping a submodule of a submodule by the outer subtype preserves rank |

The current candidate uses the map/range orientation and scalar types
consistent with these definitions. Its algebraic commute proof matches
the already present source orientation. The F4 proof's explicit coercions
and zero-subspace reduction follow the existing `m42_actual_range_loss`
shape. A redundant `rfl` after a potentially closing rewrite was removed
before the message-preserved candidate was finalized. No known API-name
mismatch remained in this read-only check.

That conclusion is limited: no elaboration, typeclass resolution, tactic
execution, exact-type comparison, axiom audit, or dependency-graph check
was performed on the new file. Dependent reductions in the actual source
join and scalar/range transports still require the parent's controlled
compact-epoch compilation.

## Downstream scope

The result supplies a nonzero condition on the **literal projected
Poincare map**. Composing with an authenticated injective physical lift
could yield physical-map nonvanishing. An actual indexed pivot still
needs coordinate transport. This does not establish a physical pivot,
finite-place affordability, new coverage, enough forms, or any terminal
acceptance by itself.

The retained arithmetic is attributed to Alpöge / Claude / Anthropic,
Apache-2.0, `lsernau/grh-lean` commit
`72fead102f663d5c7a407964a13dc0cf9d977207`. The new work keeps that source
and its hypotheses while retaining a rank bound discarded by the existing
row-rank conclusion.
