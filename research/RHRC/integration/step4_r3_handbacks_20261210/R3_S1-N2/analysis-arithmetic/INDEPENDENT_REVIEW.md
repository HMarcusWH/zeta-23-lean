# R3 S1–N2 independent mathematical/static review

Reviewer role: arithmetic_reduction subagent. This is a source and mathematical
review, not a Lean compiler, axiom, closure, dependency-authentication or alternate
checker receipt.

## Saturation candidates

The two frozen definitions in ExpectedSaturation.lean and the two public
declarations in R3SnapshotSaturation.lean have the same intended quantifier
order and domains: explicit χ; implicit b,κ,ρ; five explicit premises about
the untwisted zero, b, and κ; explicit positive amplitude function A; then
the finite-cutoff conclusion or the counting conclusion. No new parameter
has been inserted in the candidate type to assume a desired supplier.

The proof fixes A before all horizons, synchronizes only finitely many
eventual statements, and retains the actual closed rectangle at |Im ρ|.
The counting comparison concerns genuine prime natural labels. Its source
set is restricted by the same cutoff X; it does not claim a global subset
of Bad for a fixed finite horizon Y. The existing actual BadDensity theorem
supplies the coefficient and exponent. The absence of a rate for H(X) is
essential and explicitly documented.

The candidate uses the inherited R2 obstruction and eventual failure lemma.
Source inspection shows no direct call to a terminal or old/hybrid upper,
and the code introduces no new axiom or placeholder. This observation is
not a full transitive dependency certification. All inherited assumptions
and axioms must be inspected by the existing qualification machinery.

## Selection fixture review

ExpectedFinite.lean quantifies an arbitrary type in universe u, a nonnegative
weight, one finite support, a set G, and finite snapshots inside that support.
Each label outside G is eventually excluded. A recurrent lower weight bound
therefore transfers to G inside the finite support: finitely many eventual
exclusion times have a common maximum. No intersection of merely cofinal
sets is used. Good labels are permitted to occur asynchronously.

ExpectedSelection.lean fixes the actual positive per-prime amplitude A and
a horizon schedule Y tending to infinity before the cutoff recurrence
criterion. Its crucial order is ∃X before ∀N∃n. A fixed finite cutoff
eventually excludes every nongood label; all remaining passing labels are
genuinely Good. This does not claim every Good label passes every late
snapshot. The count criterion and weighted deficit criterion then give
the declared CountRich and MassInf conclusions respectively. κ need not be
positive for these general transfer statements; the supplier application
will separately impose a positive null sequence.

The completed candidate sources R3FiniteRecurrence.lean and
R3NormalizedPopulation.lean were then read in full. No mathematical gap,
hidden extra premise, or intended binder-order mismatch was found. The
generic root has one type universe, as does its independent fixture. The
actual count proof compares prime labels inside the same cutoff X. The
weighted proof uses the exact disjoint partition of allowed labels into
strictly bad and weakly passing energy labels, then contradicts a summable
Good mass K with a finite retained mass at least K+1. It does not exchange an
infinite sum and a limit.

Potential Lean library-API argument-order or elaboration errors still require
compiler verification; a static review cannot certify those. In particular,
the qualification owner was asked to check `eventually_all_finset` and
`Summable.sum_le_tsum` against the pinned Mathlib API. No source was changed
by this independent reviewer during that review.

## Complete-window moving-cutoff countercontrol

For abstract labels j≥0, define the continuous field
R_j(x)=clip(x−(j+2)^3,0,1). Its positive quadratic energy is the literal
integral over [Y,Y^(3/2)]. At Y_n=(n+2)^2, every j≥n has zero energy
because its ramp starts at or after the window's upper endpoint.
Every fixed j eventually has energy Y^(3/2)−Y, so it fails Good at κ=1
for every fixed finite amplitude.

With weights 1/(j+1) and X_n=2^(n²), the bad mass is at most H_n≤n.
The available harmonic mass is at least n² log 2, so the normalized bad
fraction is below 2/n for n≥1. Every label with (j+2)^3≤Y_n is bad for
n≥1: its energy is at least Y_n^(3/2)−Y_n−1>Y_n. These labels form a
growing prefix, proving unnormalized harmonic bad mass divergence.

The delivered countercontrols.py uses the equivalent positive-label indexing
j≥1 and weights 1/j. Its bad prefix lies below n, so the upper mass is
H_(n−1); the total available harmonic mass through 2^(n²) is at least
n²/2 by the elementary dyadic-block lower bound. Its displayed upper ratio
2/n therefore follows with no floating-point estimate. The exact primitive,
amplitude control, parity identities and normal/optimized-safe unittest
assertions were source-reviewed. The tests themselves remain finite controls
and do not certify the limiting arguments above.

An exact primitive for the squared ramp at threshold a is 0 for x≤a,
(x−a)^3/3 for a<x<a+1, and x−a−2/3 for x≥a+1. Thus the countercontrol
can be computed exactly at the integer endpoints. It is not actual
primeError and does not satisfy the project's arithmetic identities merely
because it is continuous.

## Other countercontrols

For the constant field R=1, E(Y)=Y^(3/2)−Y. A moving amplitude
A(Y)=sqrt(Y) makes E(Y)≤A(Y)Y, whereas every fixed amplitude fails the
κ=1 Good property. This identifies the amplitude quantifier error.

If the field is zero on even labels and one on odd labels, the new recurrent
finite-cutoff good-mass criterion holds with harmonic weights, because the
even-label mass is unbounded. The odd-label bad mass diverges for every
fixed positive amplitude family and every pair of cofinal cutoffs/horizons
by finite persistence. Thus the new criterion permits situations excluded
by the old uniform absolute bad-mass bound. This is a strict weakening
demonstration in an abstract model, not an actual arithmetic supplier.

Disjoint even/odd index sets are both cofinal, so intersecting two merely
cofinal families is invalid. The proofs under review instead intersect
finitely many eventual families and choose a recurrent occurrence afterward.

## Handback mathematical review

The handback template was read in full at SHA-256
`a20e147f71aacabcd150c447c1e535963441bba41ba6880ad9ee04293d4d27f7`.
Qualification/publication placeholders were deliberately outside this review.
The actual BadDensity and CompleteWindow declarations were reopened.

No invalid mathematical inference was found. The normalized weighted bound
retains the necessary horizon condition Y≥H(X), and does not claim an arbitrary
diagonal limit. The exception mass K is finite by the valid forward
MassInf-to-CountRich implication and contradiction with power-saving count.
The source witness eta=(1/4)min(1,(b-1/2)/9), at b=1/2+delta/2, gives
eta=delta/72 and the cofinal-cutoff passing fraction rate delta/144 exactly.
The strict gap kappa<3delta is preserved. The parity model proves strict
weakening of the underlying finite-snapshot inference and is explicitly
separated from the actual primeError field. Both endpoint constants and
subtracted lower-window powers are correct.

Three precision corrections were sent to the parent for its owned template:

1. In the normalized count consequence, choose the cofinal cutoffs explicitly
   X_n≥max(n,X0,2), so the assertion for every Y≥H(X_n) also retains the
   existing BadDensity cutoff. CountRich permits this choice directly.
2. Display Y≥2, s>0 and C_d≥0 in the complete-window receiver premise, and
   retain a fixed positive amplitude for the Good endpoint table.
3. Describe B_kappa^A as the log-weighted sum over `energyBadSnapshot`;
   the named Lean object itself is a finite set, not a sum.

For additional clarity, the strict-weakening claim can explicitly say
"at the finite-snapshot inference level". This avoids mistaking an abstract
continuous-field separation for an actual arithmetic counterexample.

This review did not edit the template or any governed source. It supplies
no compiler, axiom, closure or admission authority.
