# R3-03 follow-up supplier cross-review

**Result:** no substantive mathematical, quantifier, original-cap, or
same-family mismatch was found in the two reviewed candidates.  This is a
source review, not a Lean acceptance result.  All eight new public roots
across the three follow-up candidate modules remain
**CANDIDATE_UNCOMPILED**.

## Scope and identities

Reviewed at integration head
`b63f79969850e710e643470197e622c661fe8b88`, using the scratch candidates as
overlays without editing them:

| Candidate | SHA-256 |
| --- | --- |
| `followup/rank/OriginalTargetPrefix.lean` | `46991acdb181e5dddd688ae904c186f6a02a6b4cf6b047f7302c0175160cb62b` |
| `followup/SelectedEndpointSupply.lean` | `88d72017c1f2f766b973995170b247a64e5b24c8becc3c89c71b3d99b7bdad31` |
| Previously reviewed `followup/quotient/MarkedEndpointPrice.lean` | `b22052756d07c130037ae06d3002ebee051b818037fd4c433f908dbde1e264b9` |

The statements were compared in source with the frozen
`OriginalTargetPrefixExpected.lean` and `SelectedEndpointSupplyExpected.lean`
in `verification/step4-pr333/r3-s34plus-followup-20261210/expected/`.
Their binder order and displayed conclusions agree at this review level.
Kernel type comparison and inferred dependency comparison have not run.

## 1. Exact target cardinality and the original carrier

Put `alpha = (1 - 4 / D.b^2) * D.rowDim`.  The existing tagged family spans
the original selected translated ranges and has cardinality equal to their
complex dimension.  Therefore the premise `alpha <= A.n` gives
`Nat.ceil alpha <= A.n`.  The use of `Nat.ceil_le.mpr` has exactly this
meaning in the pinned Mathlib source; no extra nonnegativity hypothesis is
required.  `Nat.le_ceil` gives the original near-span inequality for the
restricted family.

Restriction by `Fin.castLE` is injective, so independence is preserved.
The construction also works for a zero target; it neither divides by a row
dimension nor adds a positive-dimension assumption.  In particular it uses
the ceiling of the original threshold, not its floor, an unrelated rounded
rank, or the full available rank.

The finite column basis is selected from the literal canonical set
`{phi | IsShort D.budget.exp phi.1.1}`.  Its dimension, spanning, and
independence assertions are inherited from the tagged-basis theorem.
The same fixed `q` and original `t` appear in the prefix witness.  Each row
retains an actual tag in `t` and a member of that common column basis.
The proof that those columns lie in `integralRamified` is the original
all-prime/all-place `IsShort` integrality argument.

The basis and prefix depend on the arithmetic datum, scale, and translate
set, before any original place, twist, or complex embedding is supplied.
No filtered-rank or row-depth assumption enters this selection.

## 2. Every complex embedding and the sharp covolume exponent

`original_short_norm` exposes the same canonical-carrier norm calculation
as the retained `Data.hybrid_short_norm`.  It retains the original seesaw
map and the same rational scale.  The declarations it calls were located
in the actual source: `Data.normSqAt_goodProjTranslate_le`,
`Data.weylNormSq_Bmu_le`, and `Data.heightPerRow_le`.

For every selected row and every `sigma : complex equiv complex`, the bound
is

\[
\operatorname{normSqAt}_\sigma(\Theta_1y_i)
\leq \exp(H-2\log d),
\qquad
H=\mathrm{mainHeight}-m\,\mathrm{remainder}
  +\mathrm{logB}\,\mathrm{budget}.
\]

The prefix covolume is obtained by applying `covolumeSq_le` to these
individual row estimates.  This correctly yields
`exp(n0 * (H - 2 log d))` for every embedding.  It does not attempt to infer
a prefix covolume bound merely by decreasing the dimension in the old full
family's exponent; that would be unjustified when the exponent is negative.

The ordinary `M48SelectedPrefix.covolume` field follows from the sharp bound
using `log_natCast_nonneg P.d` and the nonnegative natural cardinality.
The sharper bound is also returned separately and survives into
`selected_endpoint_target` on these very rows.  No `n log d` slack is spent
to prove the strict cap.

## 3. Actual endpoint charge, global quantifiers, and cap

The real prime price is explicitly

\[
\rho_p=\frac{129}{L}\,\operatorname{loss}(p)\,c\,\#t\log p,
\quad L=D.\mathrm{logB},\quad c=\dim_{\mathbf C}D.\mathrm{Column}.
\]

It depends on `D`, `w.t`, and `p`, and contains the required `log p` factor.
It is fixed before the original place and multifold twist.  The local
argument uses the same `w.q`, `w.t`, and `w.y`.  Exceptional non-level
membership gives a nonsplit served prime where the unmarked-scale test
fails; on precisely this branch `w.scale p` rewrites to the retained-scale
hypothesis required by the endpoint certificate.

At each place the full mark may be chosen locally.  The new endpoint
theorem bounds the raw fiber sum uniformly in that choice, and supplies a
matrix that works for every permitted twist.  The global receiver only
requires the weaker quantifier order allowing a matrix for each twist, so
there is no quantifier exchange.  The integer exponent or matrix is not
claimed to be independent of the place.

The comparison to the allowance uses its actual definition:

\[
\operatorname{allowedLoss}(p)=3\operatorname{loss}(p)
\quad\text{on nonsplit primes}.
\]

With `L >= 64`, one has `129/L <= 3`, hence each new charge is at most
`(#t * c) * allowedLoss(p) * log p`.  The proof does not replace
`allowedLoss` by one unit of loss.  All multipliers have established
nonnegative signs.

The total is the literal level charge plus the sum over
`(m48ExceptionalPlaces D).erase D.N`.  Membership of `N` in the exceptional
set is proved; `N` is not nonsplit.  The `sum_erase_add` join therefore pays
the level exactly once.  Its result is bounded by

\[
\#t\,c\sum_{p\in E}\operatorname{allowedLoss}(p)\log p
\leq\#t\,c\,\mathrm{budget}
\leq5\,\mathrm{rowDim}\log(1+b^2)\,\mathrm{budget}.
\]

The last step is precisely `w.count`; the original numerical cap is
unchanged.  The existing exceptional-place receiver handles every other
prime by the actual unmarked or unit-scale identity matrix.  Its finite
support and nonnegative prices supply the `IndexLe` bound for every finite
set of primes, not just for the chosen exceptional sum.

The target theorem supplies the exact-cardinality witness, explicit price,
cap, index, and sharp covolume together.  The final two roots use that same
witness to produce the literal `M48SelectedIndexSupply` and `ExactShort`.
Neither interface acquires a `delta >= 0` or positive-dimension premise.

## 4. Limits and attribution

The prefix norm argument explicitly exposes retained ordinary source
arithmetic.  The endpoint matrix retains the B051/B052 single-mark type
and physical-transfer dependencies.  These are not new independent
reconstructions of those specialist theorems.

No proof body in the two reviewed candidates directly invokes the excluded
closing marked-index theorem or excluded product-type endpoint.  Imported
modules do contain retained declarations elsewhere; only an actual
type/value/structural/instance closure can decide transitive exclusion.
This review does not certify that closure.

The conclusion is an upper bound from an actual non-diagonal source
certificate.  It neither computes physical invariant factors nor claims
to minimize arbitrary `IndexLe` cost.  No general weighted-rank optimality
theorem has been promoted from the paper derivation to Lean.

## 5. Compilation prerequisites: not ready for a narrow cached replay

Read-only inspection found the required compiled imports are not already
available.  No Lean process, cache download, build, or CI job was run.
The companion `CACHE_PREREQUISITES.json` records the static inventory.

| Check | Observation |
| --- | --- |
| Raw repository toolchain | `leanprover/lean4:v4.33.0-rc2` |
| Qualification runtime available on disk | Lean 4.35.0 at `/workspace/scratch/ea6e8b13419d/runtime/lean-4.35.0-linux` |
| Qualification Mathlib checkout | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Parent-repository object directory | Absent |
| Required selected-prefix and marked-intermediate objects | No copies found in the workspace object inventory |
| Targeted Mathlib objects | `Data.Complex.Basic`, `Data.Nat.Pairing`, `LinearAlgebra.FiniteDimensional.Basic`, and `Algebra.Order.Floor.Defs` absent from the known exact checkout's object directory |

The unmodified source import graph is substantial: static traversal of
the three candidate overlays reaches 1,160 project modules, with no
missing project source files.  Its boundary contains 186 distinct Mathlib
modules, only nine of whose objects are present in the known exact cache.
These are import statistics, unrelated to the campaign's original unit
denominator, and not a proof-dependency closure or authentication of the
objects that do exist.

An actual umbrella import occurs along
`OriginalTargetPrefix -> M48SelectedPrefix -> M47DirectEnough -> S3.Targets
-> S34.JointDefinitions -> S3.ProjectionDefinitions -> Mathlib`.
Thus merely invoking Lean on the new file is not a narrow replay using
already cached arithmetic prerequisites.  The preserved compact preparation
and exact pinned runtime are needed before fixture-first qualification can
proceed; the raw repository's default `lake` toolchain is a different epoch.

**Actual mismatch found:** none at the mathematical and source-signature
level reviewed.  **Unresolved validation:** elaboration, exact kernel type
comparison, fresh-kernel replay, four-channel closure and origin checks,
repeat, and independent/alternate qualification.
