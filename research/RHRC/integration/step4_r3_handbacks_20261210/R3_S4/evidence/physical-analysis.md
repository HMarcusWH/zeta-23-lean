# R3 S4: actual source filtration and translate uniformity

## Status and source identity

This is a mathematical derivation and a four-root Lean source candidate, not a
compiler or qualification receipt. The source base is
`9f62bf89b4e86adcdfea155c2322859bed000bdd`. The independent literal fixture was
authored before the candidate and committed by the coordinator in
`d5d0f7e17647278ed8bb3dbdf95ddfe5a73a14a4` (tree
`567a7089042d44811b7af5d47d87ede6e32a22e5`). The candidate is
`Zeta23Arithmetic/Research/Step4Compression/S4/UniversalSourceDepth.lean`.
No numerical determinant-mass bound, original supplier closure, or scientific
admission is asserted.

## 1. The source-specific fact

Write `R_s = D.m47RowRep s` and
`f_s = ((q : C) • D.projectedPoincare s).restrictScalars O`, where
`O = embValRing` for a fixed prime and place. The existing actual covariance
theorem `D.m47_actual_orbit_maps` says

`f_s = R_s o f_1`.

This equation includes the original group-order factor, good projector and
seesaw-scaled ramified inclusion. It is not a new identification of a synthetic
matrix with the Poincare map. Since `R` is a group representation,
`R_(s^-1) R_s = id`, and therefore

`ker f_s = ker f_1`

for every rational q, including q = 0. No equality of the image submodules is
implied.

There is a stronger arithmetic equality. Let

`N_theta = (integralForms iota).comap ((D.Theta theta).restrictScalars O)`.

Then `R_s` preserves `N_theta` in both directions. The proof uses
`Data.iota_principalRep`: applying the theta lift to the row action is right
translation by the actual finite `groupLift theta s`. This group lift lies in
the compact integral group. The theorem `weylGauge_mul`, together with
`Kf_le_localLevel (groupLift ...).2`, identifies the local Weyl gauge at
`g * groupLift` with the gauge at `g`. The inverse row action proves the
reverse implication. Thus, for every twist, not merely the coprime ones,

`f_s^-1(N_theta) = f_1^-1(N_theta)`.

The new public roots `m48_scaled_projected_kernel_eq` and
`m48_physical_source_preimage_eq` state these equalities literally.

## 2. Consequence for the entire source filtration

For any scalar a in O, pulling the preceding equality back along scalar
multiplication gives

`{phi : a f_s(phi) in N_theta} = {phi : a f_1(phi) in N_theta}`.

In particular, every p-power filtration layer is independent of s. Taking
intersections over twists prime to p also preserves this equality. These are
set/submodule equalities on the whole ramified source, not a selected-prefix
statement and not a comparison only of complex ranks.

Fix the literal marked image lattice

`S = Y(integralColumns) + p^jetCeil integralColumns`,
`K = S.comap ramifiedColumns.subtype`.

For a locally integral ramified column phi, the existing R2 theorem at the
identity translate supplies the least e with

`p^e phi in K + ker f_1`,  with `e <= jetCeil`.

Its physical clearing holds for every permitted twist. The actual physical
preimage equality now transports that one e to every translate, with no
change of q, phi or twist. The new root
`m48_marked_universal_source_depth` records the strengthened quantifier order:

`exists e, ... and forall s theta, coprime(p, theta.levelNorm) ->
  Theta theta (p^e f_s(phi)) is integral`.

Minimality is only in the concrete sufficient source lattice `K + ker f_1`.
It is not a claim that e is the minimum physical clearing exponent. The place
and full mark are chosen before e; no interchange with the all-place
quantifier is justified by this theorem.

## 3. Distinct translates require their actual joint map

For a finite set t of translates, use the actual map

`F_t : (t -> ramifiedColumns) -> rows`,
`F_t(x) = sum_(s in t) f_s(x_s)`.

Let `K_t = product_(s in t) K`. Each summand sends K into every permitted
`N_theta`, by the existing marked physical-integrality theorem. Linearity
therefore gives

`K_t + ker F_t <= F_t^-1(N_theta)`.

Pulling back along p^e yields the new public root
`m48_marked_sum_filtration_le`:

`p^e x in K_t + ker F_t -> p^e F_t(x) in N_theta`.

The kernel here is the kernel of the actual sum, and so includes cancellation
between distinct translated images. It must not be silently replaced by the
product of the individual kernels. The theorem includes empty t, arbitrary
source tuples and arbitrary dependence; it makes no finite-generation or
Smith-normal-form assumption.

The product of the individual kernels is contained in `ker F_t`, but the
inclusion can be strict. A shared single-map kernel does not make the
translated image lattices equal, and does not by itself remove a factor of
the number of translates from a determinant price. For example, an abstract
source map into the first coordinate and its coordinate-swap translate have
the same source kernel and denominator preimage, while their joint image has
two expensive directions. This is a diagnostic boundary, not a counterexample
for the actual arithmetic Data.

## 4. Exact smaller remaining full-source obligation

For each fixed p and place, let M be the O-span of the globally integral
ramified source `D.integralRamified`. The new equality permits every
single-translate arithmetic obligation to be stated on

`L_theta = f_1^-1(N_theta)`.

A sufficient missing estimate is a bound `E_p` fixed before all places and
all allowed twists such that

`IndexDvd M L_theta (p^E_p)`

and the weighted total of the E_p fits the original budget after paying the
level charge exactly once. Actual covariance and `IndexDvd.sup` then give the
entire caller family over t a local bound with exponent `|t| E_p`, not one
factor per caller row. If finer joint source data are available, the actual
sum-map quotient `M^t / (M^t intersect (K_t + ker F_t))` is the appropriate
place to exploit cancellation and improve this estimate. None of these
uniform determinant-mass premises is supplied by the new four roots.

This is a reduction of the unresolved arithmetic input, not a renamed
conclusion: the whole single-translate physical denominator lattice is now
literally independent of the translate. The remaining estimate still must
control determinant mass or exact finite quotient pivots, not merely the
dimension of the complex image or a maximum clearing exponent.

The original universal M48 contract itself allows the prime charge to depend
on the finite caller family, but requires that charge to be fixed before the
place and twist. A uniform source-level `E_p` is a sufficient stronger
interface; it must not be confused with that literal quantifier order.

## 5. Valuation-ring boundary

The actual scalar ring is the valuation subring of C defined by its embedding
into C_p. The source does not identify it with a discrete valuation ring
having p as uniformizer. Consequently p-power layers cannot simply be called
vector spaces over the residue field, and a dimension sum or a discrete
Smith profile requires an additional justified module-theoretic construction.
The candidate uses only concrete submodules, integral maps and the existing
finite-family determinant definition. Even finite complex dimension does not
establish finite generation over this valuation ring.

## 6. Dependency and scope boundaries

The new proofs use the actual M47 representation/covariance and theta
equivariance, the integral group-lift and Weyl-gauge invariance, and the R2
marked physical-integrality/depth bridge. They do not invoke
`Data.short_forms`, `Data.exists_indexDvd_Bmu_divisible`, the old final
prime-error upper, or the hybrid normalization as proof terms. Imports alone
do not certify that transitive dependency cut; a complete four-channel closure
audit is still required. The attributed arithmetic origin and all original
S4 unit dispositions are preserved.

No q is changed. Thus no new Archimedean cost is introduced and no alteration
of the original carrier or norm requirement is claimed. Ordinary/unmarked
zero-cost and level-Fourier receipts remain the existing receipts. The served
fixture's large uniform-clearance price remains a failure of that upper-bound
construction, not a lower bound on the actual optimum.

The practical next arithmetic task is now specific: bound the determinant
mass of the identity-translate physical source quotient, uniformly over
places and allowed twists, or prove an actual cheaper joint quotient estimate.
The all-translates quantifier need no longer force separate unproved
identifications of the single-translate source filtrations.
