# Actual physical lift, coordinate targets, and determinant price

**10 December 2026. Source and paper derivation; candidate Lean source is uncompiled.**

This note authenticates the map carrying the literal projected Poincare image
into the physical form space, and carries its exact local quotient through
the actual coordinate construction. It contributes no independent B051/B052
estimate. The R3-01 rank strengthening and R3-04 integral translate reduction
are proposed inputs with the qualification boundaries in their handbacks.

The reviewed checkout began at
`44964256cab43caaa705f900a0ddccfbbb4cb162`. The independent literal fixture
`PhysicalLiftCoordinateExpected.lean`, SHA-256
`8c026c5a42d3b960115ac8b5b46aff45d18537b8abb88adfbcd0066c1ea0f925`, was frozen
in commit `2e26ddff801870ba36966f375a496456e6d1a59f` before the candidate
`Zeta23Arithmetic/Research/Step4Compression/Continuation/M48PhysicalLiftCoordinates.lean`.
No compiler, shared cache mutation, or commit was performed by this task.

## 1. The actual lift is injective; the projected map is a different map

The retained definition in `New/Endgame/ShortAndEnough.lean` is

\[
P_s=\mathrm{projectedPoincare}(s)
 =\mathrm{goodProjTranslate}(s)\circ\mathrm{poincare}
    \circ\mathrm{scaledInclusion},
\qquad
\mathrm{scaledInclusion}
 =\mathrm{seesaw.choose}.1\,\mathrm{ramifiedColumns.subtype}.
\]

The good projection includes the original factor `Nat.card D.G`; the seesaw
inclusion includes its original scalar. Both remain inside the literal map
throughout this note. Neither is silently deleted from an arithmetic estimate.

In `New/Rows/RowVolume.lean`, the physical theta map is exactly

\[
\Theta_\vartheta=\mathrm{iotaAtLevel}(\vartheta)\circ
   \mathrm{rows.subtype}.
\]

The retained `iotaAtLevel_injective` in `New/Exchange/ChainNorms.lean` holds
for every actual multifold twist. Its proof uses the actual chain norm
formula and the triangle's weighted-chain injectivity. Composing with the
injective row subtype gives injectivity of every \(\Theta_\vartheta\).
It does not use a conclusion about row positivity, the enough-forms theorem,
or the R3-01 new rank bound as a proof input.

`M47PhysicalOrbitDefs.lean` makes the physical carrier and map literal:

\[
W=\operatorname{range}\Theta_1,\qquad
L=\mathrm{m47LiftMap}=(\Theta_1).\mathrm{rangeRestrict},\qquad
\ell=\mathrm{m47LiftEquiv}:\mathrm{rows}\simeq_\mathbb C W.
\]

Thus \(L\) is injective and inclusion \(j:W\hookrightarrow\mathrm{LevelForm}_1\)
satisfies \(jL=\Theta_1\). `M35PhysicalEnergyDefs.lean` defines `m35LiftedRows`,
`m35LiftMap`, and `m35LiftEquiv` as aliases of these exact M47 objects.
No replacement physical carrier is involved.

For a finite translate family \(s:\mathrm{Fin}(n)\to G\), define the actual
joint map on the product of ramified source spaces by

\[
F(\phi)=\sum_i qP_{s_i}(\phi_i).
\]

Injectivity of the lift gives the exact equalities

\[
\ker(LF)=\ker F,
\quad
\ker(\Theta_\vartheta F)=\ker F,
\quad
\dim_\mathbb C\operatorname{range}(\Theta_\vartheta F)
 =\dim_\mathbb C\operatorname{range}F.
\]

This includes cross-translate cancellation in \(\ker F\), repeated translates,
the empty family, and \(q=0\). It does not assert injectivity of \(P_s\) or of
\(F\). The physical theta map preserves whatever kernel the projected map
already has.

## 2. Actual coordinate matrix and the conditional indexed pivot

Let \(b\) be an orthonormal basis of the actual physical carrier \(W\), indexed
by `Fin D.rowDim`. `M43CoordinateDefs.lean` defines

\[
c_b=\mathrm{m43Coord}(b)=b.\mathrm{toBasis.equivFun},
\qquad e_b=\ell\mathbin{\mathrm{trans}}c_b.
\]

Both maps are complex linear equivalences. The field `coord` assembled by
`m43_actual_blocks_candidate` is exactly `m43Coord basis` for its constructed
physical basis. Its `actual_projection` field uses
`(D.m35LiftEquiv.trans coord).toLinearMap`. Consequently the map in the new
fixture is precisely the one used by the physical block construction when
specialized to that basis. The new fixture takes a basis as input and does
not assert that the unqualified stronger block construction has been checked.

For a supplied basis \(a_j\) of the actual ramified source, the matrix of the
single-translate coordinate map is

\[
B_{ij}=\bigl[e_b(qP_s(a_j))\bigr]_i
 =\langle b_i,L(qP_s(a_j))\rangle_\mathbb C.
\]

The second equality is the exact `m43_coord_apply` formula. The inherited
inner product is the physical inner product; no coordinate sup norm is used.
If \(q\ne0\), scalar multiplication preserves the projected image and

\[
\operatorname{rank}_\mathbb C(e_b\circ qP_s)
 =\operatorname{rank}_\mathbb C(P_s).
\]

The third frozen expectation accepts the literal R3-01 rank bound

\[
\left(1-\frac{5001}{1000b^4}\right)\dim_\mathbb C\mathrm{Column}
 \le\operatorname{rank}_\mathbb C(P_s)
\]

and its positive-rank conclusion as explicit hypotheses. It transfers that
same bound and proves \(B_{ij}\ne0\) for some actual basis indices \(i,j\).
Indeed, if every entry vanished, the map would vanish on a basis and hence
everywhere, contradicting positive rank. This can be specialized to the
short-column basis in the S34 proposal, provided that basis is supplied.

The conclusion is a nonzero complex matrix entry. It does not say that the
entry represents a nonzero class modulo the local integral target, has a
bounded valuation, or can be selected at an affordable determinant price.
A positive complex rank and a positive local denominator cost are distinct
properties.

## 3. The actual local coordinate target

Fix a prime \(p\), a place \(\iota\), and an actual twist \(\vartheta\). Put
\(O=\mathrm{embValRing}(\iota)\). The retained `integralForms` in
`Lib/Adelic/CuspForms/LevelForms.lean` consists of actual level forms whose
Weyl gauges at every argument are at most one. Define

\[
N_{\iota,\vartheta}=\Theta_\vartheta^{-1}
       (\mathrm{integralForms}(\iota))\subset\mathrm{rows},
\qquad
N^c_{\iota,\vartheta}
 =(\Theta_\vartheta\circ e_b^{-1})^{-1}
       (\mathrm{integralForms}(\iota)).
\]

The exact coordinate target is

\[
N^c_{\iota,\vartheta}=e_b(N_{\iota,\vartheta}),
\qquad
(e_bF)^{-1}(N^c_{\iota,\vartheta})=F^{-1}(N_{\iota,\vartheta}).
\]

These are identities for every twist; coprimality is not needed to change
coordinates. The separate arithmetic clearing theorems retain their original
coprimality assumptions.

Although the coordinate map uses \(\Theta_1\), the inverse reconstruction in
the displayed target uses the required \(\Theta_\vartheta\). For a nontrivial
twist, it is incorrect to replace this by the integral lattice at twist one.
For twist one, the target can also be described as the image under \(c_b\) of
the intersection of \(\operatorname{range}\Theta_1\) with the actual integral
level forms.

Orthonormality is an archimedean statement. The source does not prove that
\(N^c_{\iota,\vartheta}\) is \(O^{\mathrm{rowDim}}\), that the basis has
integral coordinate matrices at every place, or that its inverse does. No
such claim is needed for exact quotient or determinant transport. In
particular, \(O\) is used as the actual valuation domain; it is not assumed to
be a DVR with \(p\) as uniformizer.

The S34 all-embedding `normSqAt` and covolume bounds should remain statements
about the original \(\Theta_1\)-forms. The `m43_coord_norm` identity alone does
not identify those all-embedding quantities with the Euclidean norms of
arbitrarily embedded coordinate vectors. Reconstruction gives the identical
physical form, which preserves the original statement without this extra
metric assertion.

## 4. Exact surviving quotient and the same coefficient matrix

The coordinate equivalence induces an \(O\)-linear equivalence

\[
E:\mathrm{rows}/N_{\iota,\vartheta}
 \simeq_O\mathbb C^{\mathrm{rowDim}}/N^c_{\iota,\vartheta},
\qquad E([y])=[e_b(y)].
\]

For an actual source submodule \(A\) of the product source, write \(M=F(A)\).
Restriction of \(E\) identifies the physical image quotient
\((M+N)/N\), equivalently \(M/(M\cap N)\), with its coordinate version. This
requires neither \(N\subseteq M\) nor any independence of the caller family.
The corresponding actual lifted-form quotient is

\[
(\Theta_\vartheta(M)+I_\vartheta)/I_\vartheta
 \simeq_O M/(M\cap N_{\iota,\vartheta}),
\qquad I_\vartheta=\mathrm{integralForms}(\iota).
\]

Only the image quotient is asserted, not surjectivity onto the quotient of
the entire ambient final form space.

For every finite caller family \(y_k=F(x_k)\) and every coefficient matrix
\(U\) over \(O\), linearity gives

\[
\Theta_\vartheta\left(\sum_k U_{ik}y_k\right)\in I_\vartheta
\quad\Longleftrightarrow\quad
\sum_k U_{ik}e_b(y_k)\in N^c_{\iota,\vartheta}.
\]

The matrix is the same matrix on both sides. Its determinant, divisibility,
local determinant norm and logarithmic charge are unchanged. Applying this
to all finite families gives, for every \(z\in O\),

\[
\mathrm{IndexDvd}(F(A),N,z)
\quad\Longleftrightarrow\quad
\mathrm{IndexDvd}(e_bF(A),N^c,z).
\]

The candidate proves this directly using the retained `IndexDvd.map` and
`IndexDvd.comap`. These transport lemmas work over arbitrary commutative
rings; the valuation-domain hypotheses needed by separate determinant
existence theorems are neither removed nor strengthened here.

## 5. Quantitative join: zero extra transport charge, retained source price

The accompanying `M48MarkedQuotientIndex.lean` uses the full retained type
theorem `Data.IsMarked.hasType_prod_markOperator_pow`. Its exponent satisfies

\[
\ell\le3\,\mathrm{loss}(p)\,\dim_\mathbb C\mathrm{Column}
 =\mathrm{allowedLoss}(p)\,\dim_\mathbb C\mathrm{Column}
\]

at a nonsplit marked prime. Pullback to the literal locally integral ramified
source and the existing `m48_marked_physical_integral` give the same exponent
for the preimage of the simultaneous all-allowed-twists integral target.
`IndexDvd.sup` then gives an actual matrix on every eligible finite family
with determinant dividing \(p^{\ell|t|}\). The source comap and the enlarged
target do not require a ramifying retraction or a splitting of a restricted
sum lattice. The retained definition `allowedLoss` already includes the
factor three. Its global logarithmic sum is bounded by the retained budget
theorem.

The lift and coordinate result passes that exact certificate to the actual
physical quotient at **zero additional determinant charge**. It does not
improve \(\ell\), eliminate the finite-translate factor, prove a distribution
of physical depths, or supply an independent proof of the retained local
type estimate. No dimension bound on the extra physical kernel is needed
for this upper bound. An additional kernel argument would be needed only
for an additional source-specific saving.

Because \(e_b\) is fixed before the twist, the same equivalences apply to an
intersection of all permitted local targets. A matrix already clearing all
twists remains a single matrix after coordinate transport; no quantifier is
exchanged. The scalar \(q\), translates, source family and global real charge
remain at their original positions relative to places and twists.

R3-04's proposed arithmetic translate invariance can additionally identify
all single-translate preimages at the identity translate. It is not required
for the source-comap/index transport above. R3-03's proposed combined-cost
rank selection can use the same local tests and the same short forms after
coordinate reconstruction, but its depth-rank affordability estimate is not
proved by lift injectivity or nonzero rank.

## 6. Source and qualification boundary

The exact source files, Git blobs, hashes and declaration roles are recorded
in `source_authentication.json`. Public new roots are
`Data.m48_actual_lift_family`, `Data.m48_actual_coordinate_target`, and
`Data.m48_actual_coordinate_rank`. The latter retains both R3-01 inputs as
explicit hypotheses. The proof bodies do not call the old terminal index,
short-forms, enough-forms, positive-row, or selected-index suppliers. Their
imports still expose retained arithmetic; no transitive dependency-closure
qualification is asserted.

The retained theta, arithmetic and physical objects keep Alpöge / Claude /
Anthropic attribution, upstream `lsernau/grh-lean` commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0. No original registry,
source seal, claim status, toolchain pin, or peer qualification disposition is
changed. `RH_OPEN`, `C1_OPEN`, and `STEP4_INDEPENDENT_SUPPLIER_OPEN` remain.
