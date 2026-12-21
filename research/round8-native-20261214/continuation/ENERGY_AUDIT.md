# Native energy continuation: mathematical audit

## Implemented mathematical chain

The source is the sealed repaired Möbius prefix with its unchanged odd/even tail and its two consecutive repair blocks. None of the eight original foundation source files was edited for this continuation.

`ContinuousMean.lean` integrates the actual residual on every integer unit cell and then on the actual period `(2*J)!`. The continuous period integral is zero because the finite sum of the actual integer cell values is zero. Interval integrability is a separate theorem. The A04 root retains prefix cancellation, an explicit bound, periodicity, interval integrability, and continuous mean zero together.

`StepIntegral.lean` defines the complete energy with natural index `n` corresponding to physical index `k=n+1`. The summand is exactly `R(k)^2/(k*(k+1))`. A bounded measurable unit-step function is integrated cell by cell against real Lebesgue measure, with exact weight `1/(k*(k+1))`; the partial integrals converge to the full half-line integral. This proves an actual `HasSum`, hence summability, before equating the complete `tsum` and integral. The same chain proves absolute summability and complete integral identities for every signed cross term of two actual repaired sources. Strict energy positivity is witnessed by the actual residual value 1 at the positive common period.

`ZetaBernoulli.lean` retains a classical first-order Euler–Maclaurin proof from the sealed repository, isolated from its original parent imports. Its proof starts from finite Abel summation, takes the complete integral limit for real part greater than 1, proves Mellin holomorphy on the positive half-plane, and uses the identity theorem on an explicit star-convex domain. The exact upstream provenance is recorded separately.

`Mellin.lean` evaluates the actual fractional-part integral after each positive denominator rescaling. The finite prefix `[1,d]` and the complete tail `(d,infinity)` are both included. Summing these exact integrals and applying the proved reciprocal balance gives the actual residual transform on every `Re(s)>0`, `s != 1`. Complex weights are explicitly casts of the real repaired coefficients: `((repairedWeight J o e d : Real) : Complex)`. Fractional parts are also real before casting. The Dirichlet polynomial is entire and vanishes at 1. Its product with zeta has punctured limit `W'(1)`, proved from the zeta residue and the derivative slope limit; the totalized value of zeta at 1 is not used.

`FourierPlancherel.lean` isolates the actual integral-transform Plancherel supplier for `L1` intersect `L2`. `Plancherel.lean` proves those two memberships for the actual log-residual, performs the exponential change of variables, and identifies its integral Fourier transform with the residual Mellin transform. The complete critical-line integral retains all real heights, the factor `1/(2*pi)`, and denominator `1/4+t^2`. Integrability of the full frequency integrand is proved separately.

`ZeroDetector.lean` moves both the energy and Mellin integrals to the exact tail starting at `J+1`, using actual prefix cancellation. Weighted Cauchy–Schwarz and the exact power integral yield the literal lower bound `(2*Re(rho)-1)/norm(rho)^2 * (J+1)^(2*Re(rho)-1)`. The zero equation is directly `riemannZeta rho = 0`, with `1/2 < rho.re < 1`. No transform identity or lower bound is supplied as a premise. The constant is strictly positive, the estimate holds at every positive dyadic scale, and a fixed actual right zero forces the dyadic energy to tend to infinity.

`EnergyUpper.lean` supplies the exact elementary bound `E <= B^2/(J+1)` and its coefficient-cap consequence `E <= (2*C+1)^2*J`. This is a genuine endpoint upper-estimate supplier; it does not prove the full A12 rate theorem.

`DirichletParity.lean` proves the complex finite Möbius odd/even recurrences at every complex parameter and every natural cutoff, including zero. The iterated expansion retains natural halving `N/2^j`. Its complete `tsum` has finite support, explicitly because `N < 2^N`; no analytic convergence assumption is used.

## Verification boundary

Every new module listed above completed a fresh local compilation under the unchanged pinned host Lean/Mathlib configuration. Independent expected-type consumers, declaration-axiom inspection, semantic negatives, and the final authority/profile receipt are owned by the root/runtime agents. This document does not replace those receipts or claim that all 69 work packages are closed.

## A09: precise remaining analytic supplier

The archived target is: assuming the actual zero real-part supremum `Theta < 1`, for every fixed `sigma0 > Theta` and every `eta > 0`, obtain one constant valid for all `sigma >= sigma0` and all real heights `t`, bounding the reciprocal of zeta by `(2+abs(t))^eta`. At the pole the reciprocal must have its removable value zero.

The following existing sources were inspected:

- `Mathlib/Analysis/Complex/Hadamard.lean`: Hadamard three-lines results. A search of the pinned Mathlib source tree did not locate a three-circles declaration. This is a supplier-search result, not a claim that the theorem cannot be derived from other library machinery.
- `Zeta23/RHReference/Perron/FixedGapLogDerivative.lean`: `norm_logDerivative_le_of_log_growth`, `norm_riemannZeta_le_linear_height`, and fixed-gap logarithmic-derivative bounds. These contain useful classical components, but the fixed-gap result assumes a zero-free region and gives `O(log height)` for the logarithmic derivative. Integrating such a bound directly yields only a fixed polynomial loss, insufficient for every positive `eta`.
- `Zeta23/FromPNTPlus/ZetaBounds.lean`: local zeta bounds, reciprocal estimates near the classical zero-free region, and generalized vertical-line logarithmic-derivative estimates. These do not state the requested arbitrary-small-height-loss result right of the actual zero supremum.
- `Mathlib/NumberTheory/LSeries/Dirichlet.lean`: the actual Möbius Dirichlet series and reciprocal identity on `Re(s)>1`. These supply the far-right absolutely convergent region, not the intermediate region between `Theta` and 1.

The missing bridge is a quantitatively normalized holomorphic logarithm on the prescribed zero-free disks, bounded on an inner disk by the Euler-product logarithm and on an outer disk by Borel–Caratheodory, followed by concentric three-circles interpolation with exponent strictly below 1. Exponentiating and absorbing `exp(C*(log height)^alpha)` into every positive height power, and joining the bounded-height compact region to the far-right estimate, must all retain constants independent of both sigma and height. No existing theorem above is substituted for that bridge.

## A10: precise remaining sharp Perron supplier

The archived object is the sharp finite sum `sum (d<=N), mu(d)*d^(-1/2-it)`. The cutoff is the half-integer `X=N+1/2`, the truncation height is `U=X^2`, and the initial contour integrand is `X^z/(z*zeta(s+z))`. The error must be uniform in the external height `t`.

Inspected sources include `Zeta23/RHReference/Perron/LiteralPerronDirichlet.lean`, `LiteralPerronFixedGapBound.lean`, `LiteralRampMellin.lean`, `PerronHorizontalDecay.lean`, and `Zeta23/Step4Compression/Analytic/Perron/WeightedRightLine.lean`. Their inversion kernels are smoothed ramps involving `1/(s*(s-1))`, or their edge theorems assume the relevant height estimates. They do not prove the requested sharp `1/z` cutoff with the half-integer endpoint and the stated all-height truncation error.

Remaining suppliers are the sharp truncated scalar Perron kernel estimate, absolute summation of its error against the actual Mobius coefficients, the exact half-integer near-cutoff reciprocal-distance sum, the zero-free finite rectangle for the removable reciprocal zeta function, and both finite-height horizontal edge estimates using A09. The exponent bookkeeping in the archived paper is consistent: the shifted vertical exponent is `Theta-1/2+3*r/4`, the two horizontal edges have exponent `-1+2*kappa`, and `kappa=r/8`; the formal suppliers establishing those estimates are still required.

## Still open

A09 and A10 are not proved here. The A11 repaired Dirichlet upper estimate and full A12 exact rate consequently remain open, as do the Gram-conditioning and compression-rate packages beyond their separately proved finite algebra. The analytic continuation developed here does not prove zero exclusion, RH, C1, or Step 4 closure.
