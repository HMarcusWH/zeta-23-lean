# Independent review of the proposed sharper marked-source cost

Reviewer: `/root/scale_contract`. Status: independent mathematical and source-interface review only; no compilation, exact-type check, axiom audit, or source-closure pass. Reviewed `/workspace/scratch/f681b5158220/followup/evidence/sharper-marked-source-cost.md` and `proposed_marked_cost_statements.lean` against the actual retained arithmetic source. No source was edited.

## Finding

No substantive mathematical or quantifier error was found in the two proposed literal statements or the numerical tail/cost derivation. The physical and completion consequences are valid paper compositions with the retained inputs named in the note; they are not independent-source qualification results.

## Tail and literal product

Set M = m, F = f, A = a, ell = logB, X = logX, Y = logX1, tau = log(ell), and x = exp(X). The source magnitude bounds give

`M <= exp(X/2 + 2)`, `F <= exp(11X + tau/5 + P.c)`, and `A >= exp(X+ell)`.

The recorded scale chain implies `M^2 F <= x^13`, `M <= x`, and `x >= 8`. For a marked prime, `p < x1`; consequently

`2 M^2 F / x^14 <= 1/4`,
`M p / (A x^14) <= 1/4`, and
`M p x^40 / A <= 1/4`.

The last two use `Y + 40X + 4 <= ell`, and `exp(4) >= 5`, without floating-point assumptions. The natural ceiling has a nonnegative argument, so

`j = ceilNat(2 M F A / p) <= 2 M F A / p + 1`.

After expansion, these are exactly the three factors multiplying `F A / p` in

`M F (j/x^14 + x^40) <= F A / p`.

Thus the ceiling error was included, and there is no missing factor of m or f. In the replicated product only the leading m cancels its denominator. The tail still has the full `m * card(Lambda)` before using `card(Lambda) <= f`.

The actual disjoint induced-place fibers give `sum markExponent <= a*f`. The literal replicated source-cost sum is therefore at most

`((128*ell + 1)*f*a/p) * finrank Complex D.Column`.

Both proposed statements cover an empty marked set and zero column dimension. The same natural exponent from the actual `HasType.prod` proof is retained; no ceiling of the new real cap and no replacement of the integer exponent by a real number occurs.

## Uniformity and fixed rational scale

The numerical cap depends only on D and p. The marked set, integer exponent, and coefficient matrix may depend on the p-adic place. The original IndexLe contract permits that; the real charge can be fixed before every place without taking a maximum over those local choices.

An explicit allowed charge for a fixed family/translate set is zero on eligible unmarked primes and ordinary primes, the new cap times `card(t)*log p` on

`p in D.nonsplitPrimes AND NOT D.isUnmarkedScalePrime p`,

and the retained Fourier charge at N. This hard branch implies served status by the contrapositive of `isUnmarkedScalePrime_of_not_served`. It must not be described as every served prime: some served primes are eligible and remain in the identity branch.

The rational q is feasible globally: `exists_hybrid_rational_scale` realizes the finite-supported hybrid integer exponents simultaneously at every prime. No new primewise choices of q are needed. At each hard prime its exponent is exactly the retained exponent; at N the hybrid exponent is the retained level exponent; outside the support its norm is one.

The smaller determinant cost does **not** justify lowering q's retained exponent. The gauge calculation still uses

`r_p = floor(3*loss(p) - gain(p))`

on the hard nonsplit branch. The marked component has gauge exponent `2*loss(p)-gain(p)` and the jet component has exponent `loss(p)-gain(p)`. The existing lower bound `loss(p) >= 1` and the floor estimate make these components integral after the unchanged q scaling. The improved HasType cap concerns determinant index, not this gauge-clearing exponent. At cutoff `a=j` the R3-02 residual factor is `p^(j-j)=1`, so no unpaid residual clearing factor remains.

The same q, actual caller rows, translate set, and integral ramified source stay fixed throughout. Arbitrary repeated/dependent/empty caller lists are preserved by IndexDvd.comap and IndexDvd.sup; no selected-family affordability premise is introduced.

## Global numerical coefficients

For served p, `allowedLoss(p) = 3*f*a*ell^2/p`, since served implies not short. Thus

`alpha = (128*ell+1)/(3*ell^2)`

is the correct ratio between the new cap and the retained served cap. The actual level estimate is

`allowedLoss(N)*log N <= 480*budget/ell^2`,

using `log N <= 30*m*ell`, `m^2 <= 4*x`, and `a >= x*b`. N is not nonsplit, and its Fourier cost is counted once.

The resulting coefficient is correctly

`rho = alpha + 480/ell^2 = 128/(3*ell) + 1441/(3*ell^2)`.

The checks `rho(64)=3211/4096<1` and `rho(1000)<1/20` are exact rational inequalities. Using the full allowed-loss budget for the hard-prime portion is a permissible upper bound; it overcounts in the proof but does not add a second actual charge at N.

The paper completion inequalities in Section 6 are arithmetically consistent: `2*delta_new <= (8/19 + 1/(5*ell))*d*(ell*budget) <= (1/2)*d*(ell*budget)`, and the stated complement/prefix bounds then yield the required receiver budget. Replacing the hard-coded M49 tagged delta still requires constructing the new same-family index certificate; merely invoking its old tagged receipt would retain the old delta.

## Remaining qualification boundary

The calculation starts from the actual individual retained theorem `Data.IsMarked.hasType_markOperator`, and its B051/B052 dependencies remain retained/open. It avoids the old coarsened product bound and final `exists_indexDvd_Bmu_divisible`, but avoiding those two final suppliers does not qualify the entire upstream proof. The actual marked gauge, seesaw/projector transport, and level Fourier inputs also retain their existing status. No original S4 unit or independent Step 4/C1/RH claim is discharged by this review.
