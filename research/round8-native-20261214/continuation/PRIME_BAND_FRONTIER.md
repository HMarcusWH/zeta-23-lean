# The remaining prime-band proof: P01–P10

## Finding

The first missing mathematical supplier on the fixed-zero prime-band route is
**P01, `tilted_theta_density_transform` in `ThetaPrimeBands/Kernel.lean`**.
There is no native implementation of that module or root in the continuation
source. P02–P07 and P09–P10 are likewise absent. The existing
`EndpointSeparation.lean` proves useful universal arithmetic estimates, but does
not yet supply the entire P08 contract. These are missing mathematical
constructions and proofs, not work waiting only for CI or a source seal.

The new energy/Mellin/Plancherel/actual-zero results do not construct the theta
probability density, the prime explicit formula, a regular phase mesh, or one
prime-excess band valid at every dilation. They therefore cannot silently stand
in for these prime-band suppliers.

This review uses the frozen [work-package registry](../specification/verification/WORK_PACKAGES.json),
[README D1–D2](../specification/README.md),
[the original theta bridge](../specification/proofs/02-Theta-Bridge.md), and
[Theta §1 and §3](../specification/sources/Theta.md), together with the actual
current Lean declarations. It does not alter the original 69-package registry or
mark any complete package accepted.

## What the current source actually supplies

`RegularData.lean` has the actual rational regular-band definitions and a separate
`PrimeExcess` predicate. It proves complete support for the finite prime sum,
`HasSum` for the all-prime expression, cutoff independence, nonempty dilations at
positive scales, and an actual eligible prime under positive excess. Its frozen
source SHA-256 is
`9b4eb81215d40fe18c2ed6c542d4d9cfdc96715be22b87fc01478097fc417670`.
The explicit growth theorems `multiplicity_scale_tendsto_atTop` and
`horizon_scale_tendsto_atTop` close the separate scale-growth obligation. This is
real progress on P00's contracts; it does not assert the existence of a regular
family satisfying prime excess.

The frozen `Scale.lean` establishes exact parameter and exponent identities.
`MeshArithmetic.lean` proves the exact rational phase-node offset, increment,
initial value, and strict monotonicity for arbitrary positive natural D.
`EndpointSeparation.lean` proves a primality/divisibility obstruction, rational
cross-difference spacing, a near-endpoint upper bound, and the resulting
impossibility of two nearby distinct primes under explicit denominator and
nondivisibility assumptions. Those are substantive algebraic suppliers. The
actual complete mesh must still prove their assumptions uniformly for every
possible endpoint and lift.

| Package | Required supplier | Current continuation | Remaining mathematical obligation |
|---|---|---|---|
| P01 | `tilted_theta_density_transform` | No `Kernel.lean` | Actual positive theta density, correct completed-zeta normalization, all exponential moments, two-sided tails, exact transform and multiplicities |
| P02 | `zero_trace_mean_zero` | No `ZeroTrace.lean` | Actual compact convolution K, exact period sum, transform B, nonvanishing/decay, absolutely convergent actual-zero trace and annihilation |
| P03 | `density_divide_preserves_envelope` | No `DensityDivision.lean` | Right and negative-left tail division, global envelope, removable transform, repeated division at the actual multiplicities, reality |
| P04 | `fixed_right_zero_positive_band` | No `FixedZeroWitness.lean` | A single positive perturbation selecting one fixed zero pair, an actual full cosine band, uniform margin and eventual regular logarithmic geometry |
| P05 | `trace_prime_formula_lipschitz_test` | No `ExplicitFormula.lean` | Unconditional translated-kernel formula for actual von Mangoldt weights, including pole, all-zero multiplicities, trivial-zero term and mollification |
| P06 | `smoothed_prime_excess_uniform` | No `PrimeWeights.lean` | Uniform density truncation, the actual smoothed weight, support interval, prime-power and reweighting errors negligible relative to eta |
| P07 | `regular_rational_phase_mesh` | Only universal `MeshArithmetic` identities | Actual bounded mesh/terminal cell, half-open assignments, all permitted lifts and their probability law, fundamental-domain and B=26 trimming proofs |
| P08 | `prime_cell_and_endpoint_separation` | Arithmetic estimates in the correctly named module; proposed complete root absent | Bind estimates to every actual mesh endpoint; distinct prime cells; all-endpoint one-exception result; expected membership and total error |
| P09 | `one_domain_all_dilations` | No `CommonDilation.lean` | Product probability model, concentration, all-outcome breakpoint list frozen before sampling, polynomial bound, and one realization for the entire band |
| P10 | `actual_right_zero_to_regular_prime_excess` | No `PrimeExcess.lean` | Assemble one actual eventual regular family and common prime excess with the fixed-zero/fixed-q quantifier order |

The filename census is not used as a proof criterion. In particular P08 remains
incomplete despite having a source file: its generic nondivisibility premises
have not yet been established for the whole constructed mesh, and its expectation
bound has not been implemented.

## P01: the next complete deliverable

The next work should freeze an independent expected statement for the actual
kernel, then supply its proofs. In the paper's normalization,

\[
\Phi(v)=\sum_{n\ge1}
 \left(4\pi^2 n^4e^{9v/2}-6\pi n^2e^{5v/2}\right)e^{-\pi n^2e^{2v}},
\qquad
p(v)=\frac{e^{v/2}\Phi(v)}{\xi(1)}.
\]

The target is an actual probability density with

\[
\int_{\mathbb R} e^{zv}p(v)\,dv=\frac{\xi(1+z)}{\xi(1)}
\quad(z\in\mathbb C),
\]

all exponential moments, and the two-sided double-exponential envelope used in
both truncation and density division. Positivity of the positive-v series is
only the first step. Jacobi inversion must establish evenness; the two tail
bounds must justify all integral/series/derivative exchanges; the transform must
be tied to the actual completed zeta function; the zero multiplicities must be
transported to the shifted transform.

### A normalization issue to settle before writing candidate bodies

The centered density in `Theta.md` is normalized at xi(1/2). The bridge uses the
**tilted** density normalized at xi(1), with transform xi(1+z)/xi(1). Those are
not interchangeable definitions.

There is also a concrete Lean issue at the removable points. Do not define the
entire xi function by blindly evaluating `s * (s-1) * completedRiemannZeta s / 2`
at s=0 or s=1: totalized field operations at the poles do not supply the analytic
removable values. In the pinned Mathlib source,
`completedRiemannZeta_eq` states

\[
\Lambda(s)=\Lambda_0(s)-1/s-1/(1-s),
\]

and `differentiable_completedZeta₀` proves that `completedRiemannZeta₀` is entire.
A natural candidate for the entire normalization is therefore

\[
\xi(s)=\tfrac12\left(1+s(s-1)\Lambda_0(s)\right).
\]

It has the intended value 1/2 at both 0 and 1 and agrees algebraically with the
usual expression away from those points. This is a proposed implementation
choice, not an already compiled continuation theorem. Its actual equality to
the theta transform still requires proof. The primary pinned APIs are in
[Mathlib's RiemannZeta source](https://github.com/leanprover-community/mathlib4/blob/51e6992efd06126df61a496bebf8f49482a4e129/Mathlib/NumberTheory/LSeries/RiemannZeta.lean).

A useful P01 delivery sequence is: exact entire xi construction and removable
values; actual theta series and positivity; Jacobi evenness and two-sided tails;
all exponential moments; the complete transform equality; then actual-zero
multiplicity transport. None of these conclusions should be a field in an
assumption record standing in for the supplier.

## What follows P01

P02 and P03 can proceed in parallel once the exact kernel is supplied. P02 needs

\[
K=1_{[0,\ell]}*\tfrac12 1_{[-1,1]},\qquad
B(z)=\frac{(e^{\ell z}-1)\sinh z}{z^2},\quad B(0)=\ell,
\]

where ell=log(q). The finite support, endpoint convention and smoothing must
justify the period sum at every real point. The actual zero trace includes all
nontrivial zeros with their multiplicities; its local uniform absolute
convergence and termwise annihilation cannot be obtained from a finite zero list.

P03 uses

\[
D_cr(v)=e^{-cv}\int_v^\infty e^{cu}r(u)\,du
      =-e^{-cv}\int_{-\infty}^{v}e^{cu}r(u)\,du.
\]

The minus sign on the left tail is essential. The chosen c and all envelope
constants are fixed before taking the scale limit. At c the quotient transform
needs its analytic removable value, and repeated division must use the exact
order of the selected actual zero. Conjugate symmetry plus Fourier uniqueness
then yields a real perturbation bounded by the actual density.

P04 must construct one fixed perturbation and a full logarithmic cosine band at
each sufficiently large scale, not just separate favorable individual dilations. The right zero and delta are fixed
first; the prime q is fixed before any band selection. The geometric lower's
independent threshold for q remains a separate required supplier. The positive
margin is eventual for those fixed parameters and need not be uniform across all
zeros or amplitudes.

P05 is the arithmetic entry point. It needs the unconditional explicit formula
for the actual von Mangoldt distribution, with the translated compact Lipschitz
test, correct pole sign, and trivial-zero correction. The new finite Dirichlet
and energy identities are not this formula. P06 must then establish the actual
uniform errors, in particular the strict exponent identity
`Y^(-1/2)/eta = X^(-delta)`, before dropping prime powers and changing the weight
from log(p)/p to (p-1)log(p)/p².

## Completing the constructive finite branch

The existing rational node identities should be attached to
`D = ceil(m^(3/2))`, the actual coarse index range, and the exact terminal index
`ceil(D*(D+1)/(j-D))`. P07 needs a real finite set of cells with their last-step
bounds, cardinality, all lift choices and exact probability normalization. It
must prove regularity for L, its trimmed core and H, including gaps after touching
components are merged. Merely defining a record containing those facts does not
construct the family.

For P08, the missing mesh-wide work is concrete: prove denominators at most m^6;
prove the relevant numerator/denominator factors are below Y for **every**
possible lift; derive the nondivisibility hypotheses in the existing spacing
lemmas; prove distinct primes occupy distinct phase cells; and account for the
one exceptional prime in the expectation. Coincident endpoints and lifts whose
probability is zero must remain in this argument.

P09 requires a single finite product distribution of independent cell choices.
The list of possible trimmed endpoints must be formed before the choices, then
combined with all primes and the actual endpoints of H. Test each breakpoint
and a representative of each complementary interval. Every possible outcome's
prime count must be constant between successive breakpoints. Only then does the
concentration/union-bound argument yield one domain for every real dilation:

\[
\exists L^\circ\;\forall s\in H,\quad
\sum_{p:\,sp/X\in L^\circ}\frac{p-1}{p^2}\log p
\ge\log q+m^{-1+\kappa}.
\]

A proof of `forall s, exists L` would not satisfy this target. A breakpoint list
computed from the sampled outcome would not justify the required union bound.

P10 finally chooses one valid witness for each sufficiently large natural index,
using classical choice if needed, and assembles the same fixed-constant
`RegularFamily` with eventual `PrimeExcess`. No joint measurability in the index
is required. The output must be the actual family consumed by both tensor bounds,
with the same fixed prime, scales, bands and later common functionals.

## Acceptance boundary

Fresh compilation, literal consumers, standard-axiom reports, semantic controls,
source preservation and CI receipts can qualify the completed current sources.
They cannot manufacture P01–P10's missing mathematics. The first next supplier is
P01; the finite geometry can be developed in parallel, while P02–P06 and P09–P10
remain explicit mathematical dependencies. The current complete-package closure
list remains empty, and the final prime-excess theorem, tensor comparison,
Step 4, C1 and RH remain open in this native route.
