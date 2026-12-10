# Follow-up audit: actual-map rank and physical transport

## Outcome and scope

The existing three actual-map candidates contain a mathematically sound
rank-preserving transport. The read-only audit found no specific Lean API-name,
argument-order, scalar-type, or commute-orientation mismatch. Their elaboration
and qualification remain outstanding; no Lean process or package/cache operation
was run by this agent.

The original source already proves injectivity of the exact physical theta
lift for **every** `D.MFoldTwist`. Existing source also supplies the theta-one
physical carrier, exact row-to-carrier equivalence, and coordinate/range
identities. Once the actual-map candidates qualify, physical nonvanishing and
a nonzero complex coordinate entry need algebraic routing, not another
analytic estimate or generic inequality.

This does not produce a nonempty valuation-quotient pivot family. A nonzero
physical map can have integral image on the caller's lattice. The existing
B051/B052 roots permit an empty pivot set in that situation. Quantitative
surviving depth mass remains a separate arithmetic obligation.

This audit adds **no Lean source, wrapper, helper inequality, fixture, or
registry modification**. All files created by the agent are in this directory.
The shared checkout is owned by the parent.

## Snapshot and verification boundary

Initial delivered snapshot:
`1c8600954b9caafc8dd8864cf4609f6249a87ad5`.

The parent then merged the current live repair while preserving the original
fixture ancestry. The final source audit is anchored to:
`bdb69528d24bf5cb33fa80911ad9d5474b5c0c24`.

The current `M47ActualMapRank.lean` remains byte-identical to the delivered
candidate, SHA-256
`8a28a126224622241f14fd06277487044b60390c22e950f0e3bcf9960d44ee8b`.
The independently frozen fixture is still
`verification/step4-pr333/r3-s3-20261210/expected/ActualMapRankExpected.lean`
from commit `e7d644a733554b784d97940821125b3f6a0f6efb`.

API checks use immutable compact Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, the mandated Lean 4.35.0 epoch.
They do not certify the separate host 4.33/Mathlib-51e699 epoch or any compiled
object. `SourceIdentity.json` records the source comparisons.

## 1. Audit of the exact actual-map candidate

The file is
`Zeta23Arithmetic/Research/Step4Compression/Continuation/M47ActualMapRank.lean`.

| Source lines | Check | Result and unexecuted boundary |
| --- | --- | --- |
| 39-70 | F1/F2 good-image rank | Same normalized Gram and bad-mass inputs as existing M47 row rank; retains image rank instead of weakening to the whole projector. The kernel bound is oriented correctly. |
| 71-77 | Remove the normalization scalar | M21 returns `t : ℝ` with `t ≠ 0`. The candidate casts to `(t : ℂ) ≠ 0`, proves `R ∘ A = (t : ℂ) • (R ∘ Q)`, and applies `range_smul` in the right direction. |
| 94-118 | Actual arithmetic source join | The principal representation, literal Petersson Poincare pairing, local tuple projectors, bad share, chosen-level measure, and group reindex match the existing `M47ActualRowRank.lean:58-69` source join. This is the largest unexecuted dependent elaboration/rewrite site. |
| 105-116 | Original columns | `D.poincare` is literally the filling Poincare map composed with `D.columnCoords`; surjectivity of the equivalence preserves range. No replacement coordinate space is introduced. |
| 130-155 | Each actual translate | The representation is bijective; centrality gives `R(ρ(s)x)=ρ(s)(Rx)` with the correct symmetry. The group-order scalar is retained. The row subtype and linear-equivalence rank transports have the correct orientations. |
| 168-193 | Actual F4 | Bottom-comap and rank-nullity reduction follow the existing `M42ActualTrace.lean:85-116` implementation. The arithmetic loss is `c/(1000*b^4)`, producing `5001/1000`, not a rounded or doubled loss. |
| 197-210 | Positive rank | Actual column nontriviality and `b ≥ 1000` make the lower proportion positive. No row-positive premise is passed. |
| 214-219 | Nonzero map | `range_eq_bot` has the required `range f = ⊥ ↔ f = 0` orientation; the positive-rank contradiction is appropriate. |

Relevant compact API anchors:

- `Mathlib/Analysis/RCLike/Basic.lean:111`: real scalar action equals action of its complex cast.
- `Mathlib/Algebra/Module/Submodule/Range.lean:82`: `range (g.comp f) = map g (range f)`, with explicit arguments `f`, then `g`.
- The same file, line 282: `range_smul f a (a ≠ 0)`.
- The same file, line 192: `range_eq_bot`.
- `Mathlib/RepresentationTheory/Basic.lean:105`: `apply_bijective`; line 130: `asAlgebraHom_of`.
- `Mathlib/Algebra/Module/Submodule/Equiv.lean:183`: `LinearEquiv.ofBijective`; `ofBijective_apply` at line 189 is proved by `rfl`, supporting the candidate's exact underlying-map reduction.
- `Mathlib/LinearAlgebra/Dimension/Finrank.lean:120`: `LinearEquiv.finrank_map_eq`; line 131: `Submodule.finrank_map_subtype_eq`.

The candidate already opens `Fint`. The project's scoped fallback instance is
`scoped[Fint] attribute [instance low] Fintype.ofFinite` in
`Zeta23Arithmetic/Lib/General/LinearAlgebra/Base.lean:82`. The former
SourceMatch missing-scope site therefore should not be copied as an assumed
defect in this file. No speculative code repair is proposed.

Remaining formal work is concrete: elaborate the real source join, execute
the tactics and implicit-instance resolution, compare all three types with
the frozen fixture, authenticate their objects and recursive declaration
origins, check the axiom set, and enforce the old-spread/old-row-positive
exclusions. Source reading cannot replace those gates.

## 2. Minimal existing physical lift

### Exact original map and injectivity

`New/Rows/RowVolume.lean:35` defines:

`Data.Θ (ϑ : D.MFoldTwist) := D.iotaAtLevel ϑ ∘ₗ D.rows.subtype`.

`New/Seesaw/GradingsOfY.lean:149` defines `D.iotaAtLevel ϑ` on the original
principal forms, with its codomain restricted to the level/character space
specified by `lastResLevel`, `lastLevelChar`, `columnsY`, and `lastEntry`.

`New/Exchange/ChainNorms.lean:61-63` proves
`Data.iotaAtLevel_injective` for every `ϑ : D.MFoldTwist`. It uses the
original `inner_iotaAtLevel` norm identity and
`exists_isTriangle.choose_spec.eq_zero_of_weightedChain`. It takes no
positive-row premise and does not invoke a spread or enough-forms theorem.

The exact already-used proof term for row injectivity is:

`(D.iotaAtLevel_injective ϑ).comp D.rows.subtype_injective`.

Its theta-one specialization is already named
`Data.m47_theta_injective` in `Continuation/M47PhysicalOrbitCore.lean:17`.
The original all-twist theorem is sufficient; covariance and metric-distortion
modules are unnecessary for nonvanishing.

### Minimal import routing

The single existing entry module `Zeta23Arithmetic.New.Rows.RowVolume`
supplies the definition of `Θ` and imports the injection theorem by:

1. `New.Rows.RowVolume`
2. `New.Trace.GoodFormTransfer`
3. `New.Trace.LabelRigidity`
4. `New.Exchange.ChainNorms`

`New.Endgame.ShortAndEnough` directly imports `RowVolume`. Both the actual
maprank module and the integrated B051/B052 actual modules already reach
these originals through their existing imports. There is no need to add a
physical-covariance import or a new support wrapper just to obtain this fact.
Import reachability here is source routing; it is not a declaration-closure
qualification receipt.

### What transports immediately

Write `F_s = D.projectedPoincare s`. Once `F_s ≠ 0` is qualified,
injectivity implies `D.Θ ϑ ∘ₗ F_s ≠ 0` for every multifold twist. It also
preserves the dimension of each image. No near-isometry, spectral gap,
isotypic decomposition, or metric comparison is needed for either statement.

For the R2 actual scaled map `f_s = (q : ℂ) • F_s`, the same conclusion
requires the **same caller's** `q ≠ 0`. The selected witness already supplies
`q_pos`. `m48_scaled_range` in `Continuation/M48ShortWitness.lean:40`
retains the scalar and proves the equality of ranges. In the local B051
statements, `vq` also forces `q ≠ 0`, since the displayed norm of a nonzero
prime to an integer power is positive. No new rational scale should be chosen.

The kernel identity is also already covered by ordinary module algebra:

`ker ((D.Θ ϑ) ∘ₗ f_s) = ker f_s`.

For the valuation-ring restricted maps, the same statement follows from the
same injectivity. Compact Mathlib provides
`LinearMap.ker_comp_of_ker_eq_bot` in
`Mathlib/Algebra/Module/Submodule/Ker.lean:284`. This identifies the zero
kernel; it does not identify the preimage of the integral lattice.

## 3. Existing exact coordinates and nonzero complex entries

The theta-one physical carrier and exact map are already defined in
`Continuation/M47PhysicalOrbitDefs.lean`:

- line 22: `D.m47LiftedRows := (D.Θ 1).range` with the inherited physical inner product;
- line 24: `D.m47LiftMap := (D.Θ 1).rangeRestrict`;
- line 27: `D.m47LiftEquiv`, the exact bijective row-to-physical-range map.

`Continuation/M47HilbertCoordinates.lean:16` defines `m47Coord b` from an
orthonormal basis of this carrier. Lines 19 and 22 prove its coordinate and
inner-product identities. In the existing covariance construction,
`M47CovarianceReceipt.lean:38-45`, the chosen row coordinates are literally
`lift.trans (m47Coord b)`, and their inner product is the original theta
pairing. This is not an arbitrary metric on `Fin d → ℂ`.

The existing public `m47_rectangular_range` in
`Continuation/M47DirectSpectral.lean:19-38` proves:

`range (A.toMatrix p b.toBasis).mulVecLin = A.range.map (m47Coord b).toLinearMap`.

Its proof uses the exact action identity
`(A.toMatrix p b.toBasis).mulVecLin (p.equivFun x) = m47Coord b (A x)`.
The general fixed-coordinate version already exists privately at
`S3/SourceMatch.lean:30-46`; its actual use at lines 69-76 preserves the
full-column ramifying map and invokes `m24_actual_ramified_range` to identify
the original projected range.

Compact Mathlib's `LinearMap.toMatrix` is a linear equivalence
(`Mathlib/LinearAlgebra/Matrix/ToLin.lean:583`), with exact entry formula
at line 620 and action formula at line 668. Thus a nonzero map in fixed
bases gives a nonzero matrix, and hence at least one nonzero entry. All
mathematics needed for that algebraic transport is present.

The packaged physical coordinate/covariance receipt above is specifically
for `Θ 1`. All-twist injectivity is already original source. No claim is made
that the same Hilbert coordinate basis or metric identity works unchanged
for every twist; B051/B052's clearing matrices do not require that claim.

If the intended output is a nonzero row arising from an **integral** source
column, original spanning data also exists: `Data.span_short_ramifiedColumns`
at `New/Columns/ChainValuation.lean:259`, used by
`Data.hybrid_short_norm` at `Continuation/M48HybridNormalization.lean:65-82`,
provides a spanning set contained in `D.integralRamified`. A nonzero linear
map cannot vanish on that whole set. Existing `m48_tagged_basis_exists`
(`Continuation/M48TaggedBasis.lean:41`) retains actual source tags and exact
row/span identities. No new generic basis-extraction theorem is needed.

## 4. Integrated B051/B052 roots

The existing R2 supplemental register assigns all eight to scope
`physical-transfer`. Its recorded labels are `CANDIDATE_UNCOMPILED` and
`NOT_RUN_ON_COMPOSED_HEAD`; this audit does not upgrade them. Current parent
qualification may replace those labels only with exact matching evidence.

| ID | Existing root | Module |
| --- | --- | --- |
| R2-02.01 | `PhysicalIndexObstruction.identity_type_nonintegral_image` | `Zeta23.Step4Compression.Common.PhysicalIndexObstruction` |
| R2-02.02 | `PhysicalIndexObstruction.indexDvd_map_one_iff` | Same generic obstruction module |
| R2-02.03 | `PhysicalIndexObstruction.indexDvd_one_iff` | Same generic obstruction module |
| R2-02.04 | `PhysicalIndexObstruction.rational_half_scale_counterexample` | Same generic obstruction module |
| R2-02.05 | `Data.m48_selected_marked_pivot_matrix` | `Continuation.M48PhysicalIndexExamples`, line 15 |
| R2-02.06 | `Data.m48_marked_family_pivot_matrix` | `Continuation.M48PhysicalIndexTransfer`, line 164 |
| R2-02.07 | `Data.m48_marked_physical_depth` | Same actual transfer module, line 70 |
| R2-02.08 | `Data.m48_marked_physical_integral` | Same actual transfer module, line 25 |

The first four abbreviated roots have prefix
`Zeta23.Step4Compression.Common.`. The actual four use the literal `Θ ϑ`
and the original rationally scaled `projectedPoincare`. Their independent
fixture is `verification/step4-pr333/r2-b051-b052/expected/PhysicalTransferExpected.lean`.

The actual selected call site preserves the caller's `w.q`, `w.t`, and
`w.y`: `M48PhysicalIndexExamples.lean:37` calls the family theorem with
`w.scale p`, `w.t`, `w.y`, and `w.member`. It does not choose another family.

## 5. Exact quotient distinction and remaining arithmetic

Fix the actual place, full mark, translate, and original rational scale. Let
`O = embValRing`, let `R = D.ramifiedColumns`, let
`S = Y(integralColumns) ⊔ p^jetCeil * integralColumns`, and let `K` be its
comap to `R`. Let `f = ((q : ℂ) • D.projectedPoincare s).restrictScalars O`.
For an allowed twist, let

`Nϑ = (integralForms ι).comap ((D.Θ ϑ).restrictScalars O)`.

The actual proof at `M48PhysicalIndexTransfer.lean:99-109` establishes

`K ⊔ f.ker ≤ Nϑ.comap f`.

The first term comes from actual marked gauges and the seesaw/projector
integrality theorem; the kernel term maps to zero. Consequently the physical
map to the quotient by integral forms descends from the source quotient by
`K ⊔ f.ker`. Its image is the actual physical image modulo integral forms;
its kernel is the extra integral preimage modulo `K ⊔ f.ker`.
Being `O`-linear, this quotient map respects every `p`-power layer.

For a finite eligible source family, this gives the direction

`minimum physical clearing depth ≤ least source depth modulo K ⊔ ker f`.

This is exactly the direction implemented by `m48_marked_physical_depth`.
The source exponent is chosen before the multifold twist; it may depend on
the place. Theta injectivity identifies `ker(Θϑ ∘ f)` with `ker f`, but it
does **not** prove the reverse lattice inclusion
`Nϑ.comap f ≤ K ⊔ f.ker`. Therefore it does not make the source depth equal
to the minimum physical depth.

### Nonzero image versus a valuation-quotient pivot

The actual pivot theorem at `M48ServedClearance.lean:150-185` passes the
original finite row family to `exists_quotient_pivot_matrix` with the exact
integrality comap `Nϑ`. Its pivots are irredundant modulo that lattice, not
merely independent over `ℂ`. The generic theorem explicitly allows an empty
family (`Zeta23/Step4Compression/Common/ValuationQuotientPivots.lean:18-29`).

Even if the physical map has positive complex rank and a selected prefix has
positive length, all its caller rows can lie in `Nϑ`. Then the correct pivot
set is empty and the clearing determinant can be `1`. A nonempty quotient
pivot therefore requires actual nonintegrality of the eligible image,
equivalently failure of containment in `Nϑ`. Complex nonvanishing alone
cannot supply this. The existing `indexDvd_map_one_iff` at
`Common/PhysicalIndexObstruction.lean:26` states the exact zero-cost boundary.

### Missing quantitative obligation

The marked family root already gives, for its actual pivot set `J`, the
stated determinant exponent

`E = ∑ j : J, min (v j) (D.m48ProjectedClearance p)`.

It does not bound the surviving depth-layer counts or the required aggregate
`E * log p` within the selected/universal downstream cap. These are the
arithmetic quantities R3-02 must control on the same rational scale and
physical family, with the charge fixed before all required places/twists.

The retained B052 theorem is
`TwistingData.hasType_twisted_hecke` at
`New/TwistedHecke/ElementaryDivisors.lean:225-232`. It has an explicit `hY`
intertwining hypothesis and the source cost
`(z + κ * m + y) * (Nat.card X * Nat.card I)`. Its actual column instantiation
is at `New/Columns/TwistedHeckeType.lean:198-210`. It does not replace that
source factor by the physical-map rank or bound the physical surviving
quotient profile. The retained proof uses both end factors and `w_sq`; the
new rank result supplies no permission to alter them.

For several translates, the relevant source map is the **sum map** with the
same `q`, whose value is the sum of the actual scaled projected maps. Its
kernel can contain cross-translate relations beyond the individual kernels.
The existing quotient-pivot receiver correctly handles the final caller's
row family; a quantitative source-to-physical filtration estimate must also
retain those relations. There is no justified substitution of complex
spectral rank for this valuation-module calculation.

No discrete valuation or uniformizer premise has been introduced for
`embValRing`. Any proposed identification of `p`-power layers with vector
spaces over a residue field would itself need proof for the actual scalar
ring. The current finite pivot and tested-depth statements avoid assuming it.

## Classification for the parent

| Desired result | State of mathematics in current source | Remaining task |
| --- | --- | --- |
| Three literal actual-map rank/nonzero roots | Source derivation present; no concrete defect found in this audit | Actual compact-epoch elaboration, exact types, origins, axioms, forbidden closure |
| Nonzero physical map for all twists | Original theta injection + same nonzero rational scale suffice | Route qualified input into exact original maps; no new inequality or wrapper |
| Nonzero complex coordinate entry | Exact original carrier/equivalence and existing rectangular-coordinate identities suffice | Keep fixed intended coordinates and authenticate the consuming statement |
| Existing four actual B051/B052 transfer roots | Actual original maps and one-way integrality/depth transfer already present | Qualify existing roots and fixtures without conflating four generic obstructions |
| Nonempty valuation-quotient pivot | Does not follow from complex map nonzero | Actual nonintegrality on the eligible lattice is needed, if this conclusion is requested |
| Uniform surviving depth-mass / affordability cap | Not provided by actual-map rank or the existing bridge | Source-faithful quantitative physical quotient/layer estimate and same-family all-place aggregate |

Retained original arithmetic attribution is Alpöge / Claude / Anthropic,
Apache-2.0, `lsernau/grh-lean`
`72fead102f663d5c7a407964a13dc0cf9d977207`.
