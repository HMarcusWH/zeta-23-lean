# R3-07 / S2 follow-up handback

**10 December 2026 — isolated research; no scientific admission**

## Outcome

This follow-up establishes a new **paper-level estimate for the actual grouped signed residue distribution**. Put M=18480 and theta=7/8. For every finite T>=0, the argument selects one allowed prime d with the original `TwistsAvoid d (7/8) T` and

\[
\sum_{\Re\rho=7/8}|r_d(\rho)|<49/1000<1/20.
\]

The actual finite contribution below height5000 is zero for this selected prime. Its infinite tail has the explicit bound

\[
E(18480,5000)+E(18480d,\lfloor\sqrt d\rfloor)<49/1000,
\qquad
E(q,N)=\frac{2[\log(24q(N+5))+1]}{(N-1)\log(19/13)}.
\]

The same prime governs both contributions and is fixed before all observation horizons. No numerical value of a prime satisfying the required avoidance has been certified. Existence follows from a uniform conductor-height density theorem and the existing divergence of the allowed prime-class logarithmic series. The explicit size condition d>=max(10^8,T^2) is sufficient once that prime has the proved growing-height avoidance property; it is not a claim that every prime above that size is good.

This arithmetic estimate uses identified published theorems and a new explicit Jensen tail derivation. It **does not assume SevenEighthsNonvanishing**. Applying it to the full centered prime-error formula and obtaining the restricted coefficient-one endpoint still requires that premise explicitly. The published density theorem and finite zero-verification certificate have not been formalized in this repository. Therefore the signed-mass existence theorem is **DERIVED_ON_PAPER, NOT_LEAN_QUALIFIED**, and the restricted endpoint is not S2.04.

The same proof in fact bounds the total grouped residue mass in the open right strip 7/8<=Re rho<1 by49/1000. The point rho=1 is excluded, and the bound does not control the growing factors x^(Re rho-7/8).

A second new arithmetic argument reaches every fixed beta>1/2. Adapting the arbitrary complex coefficient estimates and upper fourth-moment proof of Heath-Brown, then the arbitrary-family detector of Corrigan--Zhao, gives a fixed-complex-character quadratic-twist density estimate. It selects cofinally many allowed primes avoiding through d^a for every fixed positive a<(2beta-1)/(4(1-beta)). A wider explicit Jensen estimate then proves, for one such prime, actual signed mass less than1/10 on the beta boundary and throughout beta<=Re rho<1. The finite contribution below5000 is zero and the remaining same-prime tail is explicit. Constants are not claimed uniform as beta approaches1/2. This derived corollary is proved on paper; it is not the literal statement of a published pure-quadratic theorem and has no Lean qualification.

The detailed proofs, including principal and imprimitive characters, exact signed occurrence grouping, all constants, actual conductor injection, matrix restrictions, the complex-character adaptation and circularity limits, follow in Parts I--III below.

## Source delivery

- Assigned immutable base: `9f62bf89b4e86adcdfea155c2322859bed000bdd`.
- Prior isolated R3 S2 input: `b62a4dc4164e508ea5f2869f2beaeea3b3bc2d23`.
- Follow-up branch: [research/step4-r3-s2-followup-20261210](https://github.com/HMarcusWH/zeta-23-lean/tree/research/step4-r3-s2-followup-20261210).
- Exact hosted follow-up head: [`e49e2f19120c057d4c7deaa94f5b08d05e075ee9`](https://github.com/HMarcusWH/zeta-23-lean/commit/e49e2f19120c057d4c7deaa94f5b08d05e075ee9).
- Exact source tree: `77fdb58fe57f4212486321cabbfae95ef823f7d0`.
- [Incremental source comparison](https://github.com/HMarcusWH/zeta-23-lean/compare/b62a4dc4164e508ea5f2869f2beaeea3b3bc2d23...e49e2f19120c057d4c7deaa94f5b08d05e075ee9).

Both incremental and cumulative patches are supplied and replayed in isolated Git indexes. Hosted and local commit histories are different objects with identical authenticated trees; their complete mapping is in the manifest. Original freeze commits and every explicit fixture successor remain ancestors. PR333, main, source pins, frozen registries, calibration and admission state were not changed.

The source adds five Lean modules: actual explicit tails, elementary logarithmic summation, generic Cesaro analysis, finite frequency PSD, and the actual prime-error bridge. It also repairs one reversed addition step in the existing `EndpointResidueControl` proof without changing its statement or original expectation. Three complete research notes accompany the source.

## Formal verification disposition

| Source or comparison | Fresh result | Exact limit |
| --- | --- | --- |
| R2-07.01 and R2-07.02, generic endpoint roots | Original fixture, repaired candidate, rigid proposition/universe/binder checks, allowed axioms, positive comparator and four comparator negatives PASS | Narrow source-bound checks; full composed driver and full qualification NOT_RUN |
| `BoundaryCesaro` | Fourteen declared supporting theorems compile at canonical logical path | No actual arithmetic root or full dependency qualification implied |
| `BoundaryFrequencyPSD` | Final source implemented; last attempt RESOURCE_BLOCKED | Final two local repairs were not confirmed; no successful final object |
| `LogTailCheck` scratch prototype | Both elementary proof bodies compile | Prototype origin only; no transfer to the promoted module |
| `LogTailBound` canonical support | Retrospective fixture attempt ended signal-9 with empty log under paging | Candidate and named-export consumer NOT_RUN; retrospective fixture is not an independent qualification fixture |
| Two `ActualBoundaryFrequency` roots | Complete proposed actual proof bodies and literal expectations | NOT_COMPILED; no added mean, symmetry or PSD premise |
| Two `SignedBoundaryTail` roots | Complete proposed actual proof bodies and literal expectations | NOT_COMPILED; no hNV, avoidance or supplied-tail premise |
| Full actual mass existence theorem | Complete paper proof from published inputs | No Lean body is claimed for the density/finite-certificate composition |
| Fixed-complex-twist density and all-beta strip mass | Complete paper derivation, independently audited | No Lean body or qualification; no all-height fixed-prime avoidance conclusion |

The PSD attempt timed out after180seconds with only7.50seconds user CPU,62.25seconds system CPU and327,849 major page faults. The canonical tail fixture ended signal-9 after151seconds with an empty log. These are explicit execution limits, not theorem rejections and not passes. The actual continuation cone contains1,196 project modules,1,150 unmaterialized in the sparse checkout. No broad build or source-policy workaround was attempted.

The generic endpoint repair was prompted by a real Lean diagnostic: `add_le_add_left hseries _` produced the summands in the wrong order. The repaired proof uses `simpa only [add_comm]`. The unchanged original expectation and repaired source then passed exact comparisons. Their axiom printouts contain exactly `propext`, `Classical.choice`, and `Quot.sound`.

The new frequency fixture needed two recorded syntax/import-scope successors: `ComplexOrder` scope, and four literal reserved-token substitutions from lambda to `freq`. The initial freeze bytes remain retained. The elementary tail expectations were written after the prototype and are expressly labelled retrospective. No qualification is assigned from the mere existence of a fixture.

The evidence retains54 source-bound compiler inputs, exact failed and repaired snapshots, raw logs, runtime revalidation, and194 successfully generated files in a verified object archive. Thirty missing Mathlib dependencies were freshly compiled. Mixed cache recovery is not an independent dependency rebuild. Four-channel closure, fresh stock repetition, independent rebuild, alternate checking, the composed driver and admission remain NOT_RUN. The original semantic S2 controls remain distinct from the comparator negatives that passed.

The exact rational diagnostics run in normal and optimized Python modes with explicit checks that remain active under optimization. They certify logarithm enclosures, the finite/tail constants, density exponent arithmetic, prime-class diagnostics, and the exact negative3x3 quadratic form. They do not compute any L-function zero or supply a numerical avoidance certificate.

## Original and prior comparison dispositions

| Unit or comparisons | Disposition |
| --- | --- |
| S2.01 | Original conditional Landau support retained, no new qualification of the actual root |
| S2.02 | Original conditional full-supplier-to-RH receiver retained, no new qualification |
| S2.03 | Historical calibration isolated and untouched |
| S2.04 | OPEN; no all-beta independent supplier or all-height fixed-prime avoidance proved |
| R2-07.01–.02 | New narrow exact source/type/binder/axiom evidence after the proof repair |
| R2-07.03–.06 | Quantization source unchanged, actual arithmetic targets uncompiled here |
| R2-07.07–.09 | Conditional actual endpoint source unchanged, uncompiled here |
| R2-07.10 | Actual arbitrary-amplitude growth obstruction unchanged, uncompiled here |
| Prior R3-07.01–.02 | Earlier all-height equivalence and signed-budget receiver preserved; no new qualification assigned |

## Exact peer handoff and remaining task

**R3-06 / R3-05:** the new supplied arithmetic statements are the actual signed boundary/right-strip mass bounds for one allowed d, selected after caller beta,T and before horizons. At7/8 the bound is49/1000; for every fixed beta>1/2 the wider bound is1/10. In the latter statement beta-avoidance implies the original7/8 finite-height requirement when beta<=7/8; for larger beta one may also exclude the original fixed-height bad set, as detailed in Part III. With separately supplied `SevenEighthsNonvanishing`, the existing receiver gives an eventual coefficient-one upper at exponent7/8. No rich population, all-positive-kappa energy theorem, balanced second-scale residual, or moving-cutoff replacement is inferred from this handoff.

**R3-08:** the selection proof needs no APVK or PNT-in-progressions input. It uses Montgomery's uniform conductor-height density estimate and the pinned qualitative logarithmic prime-class divergence. The all-moduli `SevenEighthsNonvanishing` premise, including the complete principal-character exception, remains separate. Published finite GRH verification through a fixed height is not a substitute for that all-height premise.

**Formal next task:** restore the actual source cone and check the four proposed actual roots; before doing so, finish the currently resource-blocked generic PSD and canonical tail-support checks. The substantive new arithmetic inputs still needing formal proof/certification are the actual bad-prime count with its primitive-conductor injection, and the finite nonvanishing certificate for conductors dividing18480. They must not be added as axioms. The manifest provides exact scopes, literal expectations, hashes, source history, missing phases and replay commands.

**Mathematical next task:** the new growing-height mechanism reaches each fixed beta>1/2, and even the entire strip has small total unweighted signed mass. This still does not suppress a surviving term strictly to the right of beta. The remaining task is an exact cancellation theorem for those actual signed orders at all heights, or genuinely independent nonvanishing strong enough to remove them. Using the desired S2 conclusion to provide that input would be circular.

`proof_acceptance=false`, `independent_supplier_admitted=false`, `RH_OPEN`, `C1_OPEN`, and `STEP4_INDEPENDENT_SUPPLIER_OPEN` remain in force.

---

# Part I — actual signed arithmetic estimate

# R3-07 follow-up: actual signed boundary mass

**10 December 2026. Research result, not scientific admission.**

This note proves a new paper-level estimate for the actual residue distribution
at real part 7/8. It identifies the classical theorems used, the exact finite
verification range, and the formalization gap. The Lean files accompanying this
note are candidates until their individual qualification receipts say otherwise.
No global RH/GRH assumption is introduced. `SevenEighthsNonvanishing` remains an
explicit premise of every application of the centered explicit formula. Its
literal meaning is nonvanishing of every Dirichlet L-function at Re s>7/8,
except for the principal-character pole at s=1. It is not asserted here.

## 1. Main result and its precise status

Put M=18480, phi(M)=3840, theta=7/8, and let d be an allowed prime. For an actual
site rho in the open critical strip, write

\[
U(\rho)=\sum_{\chi\bmod M}\operatorname{ord}_{\rho}\widetilde L_\chi,
\qquad
V_d(\rho)=\sum_{\chi\bmod M}\operatorname{ord}_{\rho}
  \widetilde L_{\chi\otimes(\cdot/d)}.
\]

The source's signed residue is exactly

\[
r_d(\rho)=\frac{U(\rho)-V_d(\rho)}{3840\rho(1-\rho)}.
\tag{1}
\]

Subtraction occurs after casting the natural orders. Coincident zeros are
grouped before taking norms; the proof does not match characters pairwise.
Define the three all-height boundary masses

\[
A_d=\sum_{\Re\rho=\theta}|r_d(\rho)|,\quad
A_U=\frac1{3840}\sum_{\Re\rho=\theta}
  \frac{U(\rho)}{|\rho(1-\rho)|},\quad
A_{V,d}=\frac1{3840}\sum_{\Re\rho=\theta}
  \frac{V_d(\rho)}{|\rho(1-\rho)|}.
\]

**Paper theorem.** Using Montgomery's published uniform conductor-height density
theorem and Platt's published finite verification, there are cofinally many
allowed primes d with `TwistsAvoid d (7/8) (sqrt d)`. Along those primes,

\[
A_{V,d}\longrightarrow0,\qquad
\sum_{\Re\rho=\theta}
 \left|r_d(\rho)-\frac{U(\rho)}{3840\rho(1-\rho)}\right|
 =A_{V,d}\longrightarrow0.
\tag{2}
\]

The fixed-modulus mass satisfies the explicit bound

\[
A_U\le
\frac{2\,[\log(24\cdot18480\cdot5005)+1]}
 {4999\log(19/13)}
<\frac3{125}=0.024.
\tag{3}
\]

Consequently, for every finite T>=0 one may choose **one** allowed prime d such
that `TwistsAvoid d (7/8) T` and

\[
A_d<\frac{49}{1000}<\frac1{20}<1.
\tag{4}
\]

The same prime governs the finite part and the infinite tail. The selection is
made before the eventual observation cutoff. Equation (4) is an actual signed
residue estimate on paper, derived from identified theorems; it is not an
assumed small-budget input. A numerical value for the selected prime has not
been certified. In particular, no finite-height avoidance certificate for the
illustrative prime 9239 is claimed.

In fact, the same paper proof gives the stronger actual estimate

\[
\sum_{7/8\le\Re\rho<1}|r_d(\rho)|<49/1000.
\tag{4a}
\]

The Jensen disks below cover the entire horizontal width from7/8 to1;
their maximum distance from the center occurs at the left endpoint. Both
the finite untwisted certificate and the selected twisted avoidance apply
to that whole rectangle. Thus every estimate below also bounds the total
absolute grouped residue mass in this open right strip. The point rho=1
is excluded. The new Lean tail candidate states only the boundary version;
the strip strengthening is a paper corollary. No control of the growing
factors x^(Re rho-7/8) is inferred from this unweighted mass bound.

**Formal boundary.** Montgomery's quantitative density theorem and the finite
zero-verification certificate are not proved or imported as axioms in the
current Lean dependency cone. Therefore (2)--(4) are not qualified repository
theorems. The new unconditional explicit-tail candidate and actual Cesaro/PSD
candidates have their own separate execution status. This note does not close
S2.04.

## 2. A fully explicit tail from the actual source

Let L=log(19/13)>0. For every character chi modulo q>=1 and integer N>=5,

\[
\sum_{\substack{\Re\rho=7/8\\|\Im\rho|\ge N}}
\frac{\operatorname{ord}_{\rho}\widetilde L_\chi}
 {|\rho(1-\rho)|}
\le E(q,N):=
\frac{2[\log(24q(N+5))+1]}{L(N-1)}.
\tag{5}
\]

No unknown zero-count constant, hNV, twist avoidance, selected-prime upper, or
zero-location assumption occurs in (5). The original source already gives
the explicit growth bounds used in its proof:

* `Zeta23.ThmE.LFunction_growth_right_uniform`: for a nonprincipal character,
  |L(s,chi)|<=8q(|Im s|+3) when Re s>=0.15.
* `Zeta23.ThmE.LFunction_lower_bound_two`: |L(2+it,chi)|>=1/3.
* `Zeta23.RvM.zeta_growth_right_at`: the conductor-one bound
  |zeta(s)|<=(20/3)(|Im s|+3), away from the pole as specified there.
* `order_entireL_eq_primitive`: exact order transport through the principal
  correction and imprimitive Euler factors in Re s>0, away from s=1.

These source declarations retain their Anthropic / Alpoge / Claude provenance,
Apache-2.0 notices, and the arithmetic port at
`lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`.

### 2.1 Boundary-specific Jensen windows

In band n<=|Im rho|<n+1, n>=5, use the two centers
c=2+i(n+1/2) and its negative-ordinate counterpart. Normalize
G(z)=L(c+1.9z)/L(c). The boundary segment fits in |z|<=0.65 because

\[
(9/8)^2+(1/2)^2=97/64<(247/200)^2=(1.9\cdot0.65)^2.
\]

Use the outer Jensen radius 0.95. Its physical radius is 361/200=1.805,
so its real part stays above 0.195, within the explicit growth domain.
The normalized function is analytic on a neighborhood of the unit disk:
1.9*1.05<2. At these high centers the zeta pole is outside this neighborhood.
The normalized growth bound is 24q(|t|+5). Jensen therefore bounds each
closed unit-height boundary window by

\[
\frac{\log(24q(|t|+5))}{\log(19/13)}.
\]

Two windows cover both signs of the ordinate, with integer endpoints included.
No reflected half-strip factor is paid. Thus the actual boundary-band count,
with analytic multiplicities, is at most

\[
\frac{2\log(24q(n+6))}{L}.
\tag{6}
\]

Primitive reduction only reduces q; conductor one uses the separately stated
zeta bound. This proves (6) for the actual entire-character orders, including
the principal and imprimitive cases.

### 2.2 Discrete tail summation

Both factors in the pole denominator have norm at least |Im rho|, so its norm
is at least n^2 on band n>=5. For A>=1 and x>=5, direct algebra and
log(1+u)<=u give

\[
\frac{\log(A(x+6))}{x^2}\le
\frac{\log(A(x+5))+1}{x-1}
-\frac{\log(A(x+6))+1}{x}.
\tag{7}
\]

To check (7), write g=log(A(x+5))>=0 and
ell=log((x+6)/(x+5))<=1/(x+5). After multiplying by positive denominators,
the required inequality is (g+x)/(x-1)>=(x+1)ell, which follows from
x/(x-1)>1>(x+1)/(x+5). Finite telescoping bounds every partial tail; the
nonnegative finite sums are uniformly bounded, hence genuinely summable.
This avoids treating an undefined infinite sum as zero. Combining (6) and
(7) proves (5).

Average (5) over all 3840 characters, with levels M and Md respectively.
For **that same d**, the grouped signed tail is bounded by

\[
\boxed{\quad
\sum_{\substack{\Re\rho=7/8\\|\Im\rho|\ge N}}|r_d(\rho)|
\le
\frac{2\{2\log(24M(N+5))+\log d+2\}}{(N-1)\log(19/13)}.
\quad}
\tag{8}
\]

This uses |U-V|<=U+V after preserving the actual signed numerator. It does
not assert that the unsigned majorant is equal to the grouped mass.

Exact rational interval diagnostics give an upper bound below 0.524 at
d=9239,N=500. This is solely a tail certificate. Prime 9239 is in the allowed
class, but its low-height avoidance has not been numerically certified here.
The unrelated served-pair prime 535919 is congruent to18479, not9239, moduloM;
its unconditional tail evaluation is never used as an allowed S2 witness.

## 3. Certified finite contribution for the untwisted family

Platt's *Numerical Computations Concerning the GRH*, Theorem7.1 in the 2013
author version, verifies all primitive Dirichlet characters of conductor
q<=400000 through height at least 10^8/q. Its Theorem3.2 defines the counted
region with |Im s|<=t0, so ordinate zero is included. This matters for possible
real zeros; no exceptional real character is silently omitted.

Every primitive conductor of a character modulo18480 divides18480. Hence
the common verified height is at least

\[
10^8/18480>5411>5000.
\]

The conductor-one case is zeta: rigorous positive-height verification far
beyond5000 is supplied by Platt--Trudgian. At the real site7/8, the positive
paired alternating eta series and zeta(s)=eta(s)/(1-2^(1-s)) show zeta(s)<0
for0<s<1. Negative ordinates follow by conjugation. Imprimitive Euler factors
and the principal correction are analytic units at the boundary, as in the
existing exact order-transport source.

Therefore the actual untwisted contribution at |Im rho|<5000 is zero.
The high part is bounded by E(M,5000), proving (3). A rational certificate
uses log(19/13)>777/2048 and log(2219817600)<87/4 to obtain

\[
E(M,5000)<13312/554889<3/125.
\]

The first logarithm inequality follows from two positive terms of the atanh
series at3/16. The second follows because the exponential series for87/4
truncated through degree26 already exceeds2219817600. The evidence includes
these exact rational comparisons and independently tighter rational intervals.

This is a finite-height certificate supplied by a published rigorous
computation, followed by our explicit infinite tail. It is not a fresh local
zero computation, and the original numerical certificates have not been
replayed by Lean in this task.

## 4. A quantitative prime-selection mechanism that makes its own tail small

The old finite-height selector fixes a height before its implicit constants.
Its compact Gaussian-Mellin lower bound decays exponentially with that height;
the previous proof therefore does not justify a polynomial-height choice.
We use a different published estimate, uniform in conductor and height.

Montgomery's Theorem1, equation(4), bounds the sum of zero counts over all
primitive characters of conductor at most Q by

\[
\sum_{q\le Q}\sum_{\psi\bmod q}^{*}N(\sigma,H,\psi)
\ll (Q^2H)^{3(1-\sigma)/(2-\sigma)}\log^{13}(QH).
\tag{9}
\]

The original paper and the precise modern restatement in Inoue, Lemma1,
were checked. We use sigma=6/7<7/8 to avoid any strict versus non-strict
zero-count boundary convention. All zeros needed here are counted under
either convention. The modern statement explicitly counts |Im rho|<=H,
including ordinate zero; exceptional real zeros are not omitted.

Call a prime d bad if some actual twist has a zero with real part at least7/8
and absolute ordinate at most sqrt(d). For d>11, a primitive ancestor chi*
of conductor f|M twists to a primitive character of conductor fd. The exact
`quadTwist` source has level Md; there is no unmentioned d^2 or4d factor.
Different such primes cannot yield the same primitive conductor: its unique
prime divisor greater than11 is d. Thus selecting one character/zero witness
per bad prime is injective into the family counted by(9). For d<=X, take
Q=2MX and H=sqrt(X). This covers the strict modulus cutoff in the original
paper as well as the non-strict modern convention. With sigma=6/7 the density
exponent is3/8, giving

\[
\#\{d\le X:d\text{ bad}\}
\ll_M X^{15/16}\log^{13}X
\ll_M X^{31/32}.
\tag{10}
\]

There is no division by3840: a bad prime supplies at least one counted zero.
Coincident zeros and repeated original characters only increase the majorant.
Zeros with real part at least1 are already excluded by the source's ordinary
entire-L nonvanishing, so every witness is a nontrivial zero counted in(9).

Equation(10) implies summability of sum_bad log(d)/d. On the dyadic block
[2^k,2^(k+1)), its contribution is at most a constant times
(k+1)2^(-k/32), a summable series. The pinned Mathlib theorem
`ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div` says
the same series over primes in an invertible residue class is not summable.
Our class9239 modulo18480 is invertible. Therefore good allowed primes are
cofinal. **No fixed-modulus APVK supplier or prime-counting asymptotic is
used in this selection step.**

For one such good prime put N=floor(sqrt(d)). The actual twisted contribution
below N is exactly zero, and (5) gives

\[
A_{V,d}\le E(Md,N)
\le\frac{2[\log(24M(N+1)^2(N+5))+1]}{L(N-1)}
\longrightarrow0.
\tag{11}
\]

Here d<(N+1)^2. This is an explicit quantitative infinite-height tail for
the same prime whose finite-height avoidance was proved. There is also an
explicit sufficient size threshold: for N>=10000,

\[
E(Md,N)\le
\frac{2[\log(192MN^3)+1]}{L(N-1)}
\le\frac{2[\log(192M\,10000^3)+1]}{9999L}
<\frac{180224}{7769223}<\frac1{40}.
\tag{11a}
\]

The middle majorant decreases for N>=10000: its derivative has numerator
3(N-1)/N-[log(192M)+3log N+1]<0. The exact numerical certificate uses
log(192M*10000^3)<43 and L>777/2048. Thus choose one good allowed prime
d>=max(10^8,T^2), possible by cofinality. Its actual avoidance reaches T
and its tail satisfies(11a). No numerical upper bound on the location of such
a good prime is asserted. For this single choice,

\[
A_d\le A_U+A_{V,d}<3/125+1/40=49/1000<1/20.
\]

One common finite-height split can now be stated literally. The chosen d has
sqrt(d)>=10000, so both U and V_d vanish on the boundary below height5000.
Consequently

\[
\boxed{\quad
A_d^{<5000}=0,\qquad
A_d^{\ge5000}\le E(M,5000)+E(Md,\lfloor\sqrt d\rfloor)
<49/1000.
\quad}
\tag{11b}
\]

The twisted contribution between5000 and its larger avoidance cutoff is also
zero. This is a certified finite part and an explicit infinite tail of the
same actual signed distribution for the same d, with no switch of witnesses.

This completes the proof of(2)--(4). The proof never changes d while taking an
observation horizon to infinity. It does not claim that this d avoids zeros
at every height; high twisted boundary zeros may remain, with the displayed
small total weight.

Under the separately retained hNV, the centered formula and existing
strict-left summable-series estimate now give the restricted coefficient-one
endpoint upper for this d. The nonvanishing premise is necessary to remove
possible source terms with real part greater than7/8.

## 5. Genuine higher-dimensional arithmetic restrictions

The accompanying actual-frequency candidate starts with the signed occurrence
formula, proves Cesaro coefficient extraction, derives conjugate symmetry from
the real source, and obtains, for distinct real frequencies lambda_i,

\[
H^d_{ij}=\delta_{ij}-r_d(7/8+i(\lambda_i-\lambda_j))\succeq0
\tag{12}
\]

from hNV and the eventual one-sided endpoint upper. It does not add PSD or
Cesaro extraction as a premise of the actual theorem. The full analytic
derivation is recorded in the accompanying boundary-frequency theorem note.

For an endpoint family that selects d after every finite caller height, fix the
matrix first and select d avoiding all its differences. Twisted orders then
vanish entrywise. Define

\[
b(t)=\frac{U(7/8+it)}{3840[(7/64+t^2)-(3/4)it]},\qquad
\alpha=1-b(0)=1-U(7/8)/420.
\]

Then the same matrix with entries delta_ij-b(lambda_i-lambda_j) is PSD and
independent of d. Each finite test uses one prime throughout. Removing d
entrywise does not assert one prime survives all heights.

The one-dimensional condition gives U(7/8)<=420. The two-dimensional one gives
|b(t)|<=alpha for nonzero t. Three frequencies0,t,2t additionally require

\[
\alpha^3-\alpha\,[2|b(t)|^2+|b(2t)|^2]
-2\Re\{b(t)^2\overline{b(2t)}\}\ge0.
\tag{13}
\]

This is genuinely stronger. A synthetic integer profile U(7/8)=0,
U(7/8+/-i/10)=400, U(7/8+/-i/5)=0 respects the exact denominator and conjugation.
Every two-dimensional principal minor is positive, since
|b(1/10)|^2=250000/457929<1. But the three-dimensional determinant and an
explicit quadratic form both equal -42071/457929<0. These are exact rational
diagnostics, not assertions about any actual L-function zeros.

There is also a whole hierarchy. Test(12) at lambda_j=jt, j=0,...,n-1,
against the all-ones vector. Since every untwisted coefficient has nonnegative
real part,

\[
b(0)+2\sum_{k=1}^{n-1}(1-k/n)\Re b(kt)\le1.
\tag{14}
\]

Already discarding k>=2 and letting n grow proves the stronger actual
multiplicity restriction

\[
\frac{U(7/8)}{420}+
\frac{U(7/8+it)(7/64+t^2)}
 {1920[(7/64+t^2)^2+(3t/4)^2]}\le1\quad(t\ne0).
\tag{15}
\]

Its phase-uniform consequence is |b(t)|<=(2/sqrt(7))*alpha, strictly improving
the two-dimensional coefficient1. Indeed
|(7/64+t^2)-(3/4)it|/(7/64+t^2)<=4/sqrt(7).
Integer multiplicities can make(15) force zero where the two-dimensional
inequality still permits order one. No arbitrary signed coefficient may be
substituted when discarding terms: the nonnegative real parts are specific to
the untwisted actual order formula after avoidance.

The matrix restrictions still do not imply nonvanishing. A synthetic spectrum
with U(7/8)=0, one conjugate pair at t=+/-10 of order one, and no other entries
has2|b(10)|<1. Its entire Fourier series is bounded above by1, so every such
matrix is PSD despite a nonzero boundary coefficient. This checks the precise
logical limit of the restriction.

There is a further distinction between algebraic strength and new information
about this actual family. The mass estimate above already implies every finite
matrix test with a uniform positive margin. For distinct frequencies, the
differences in each row are distinct, so the sum of absolute values in any row
of R=(r_d(theta+i(lambda_i-lambda_j))) is at most A_d. With conjugate symmetry,
the elementary inequality 2|z_i z_j|<=|z_i|^2+|z_j|^2 gives

\[
z^*(I-R)z\ge(1-A_d)\sum_i|z_i|^2.
\tag{16}
\]

Thus the selected signed matrices have margin greater than19/20, and the
untwisted matrices have margin greater than122/125. Conjugate symmetry here
also follows directly by conjugating the full character family and using that
the Legendre twist is real. Higher dimensions really strengthen the scalar
condition as an abstract arithmetic restriction, but after(3) they provide no
additional exclusion for the actual untwisted family. In particular, they
cannot be used to manufacture a contradiction or remove hNV.

## 6. A stronger near-half density route, and the remaining all-height gap

For a prime-dependent avoidance height d^a, the general density estimate needs
(2+a)*3(1-sigma)/(2-sigma)<1 to leave a sublinear number of bad primes. Some
a>0 is possible only for sigma>4/5. This particular general-family estimate
therefore does not approach1/2.

The companion `UNIFORM_TWIST_DENSITY.md` supplies a different paper argument
for the exact fixed complex-character twist family. It adapts the arbitrary
complex coefficient bounds and upper fourth-moment proof of Heath-Brown,
then the arbitrary-family detector of Corrigan--Zhao. For each fixed primitive
xi of conductor f and primitive quadratic eta of conductor q comparable to Q,
coprime to f, it derives

\[
\sum_\eta N(\beta,T,\xi\eta)
\ll_{\xi,\beta,\varepsilon}
(QT)^\varepsilon(Q^3T^4)^{(1-\beta)/(2-\beta)}.
\]

Consequently, cofinally many allowed primes avoid the actual twist family
through height d^a whenever

\[
\tfrac12<\beta<1,\qquad
0<a<\frac{2\beta-1}{4(1-\beta)}.
\]

The constants are not asserted uniform as beta approaches1/2. The paper
retains xi(n), including xi(l^2), inside the arbitrary complex coefficients;
it does not quote a pure-quadratic theorem as though its statement already
covered complex base characters. Neither nonvanishing nor the desired S2
conclusion enters this derivation.

With inner Jensen radius17/20 and the same outer radius19/20, the explicit
tail extends uniformly to every fixed beta>1/2, replacing log(19/13) by
log(19/17). The same published finite certificate and one selected prime then
give actual signed boundary mass less than1/10, with zero finite contribution
below5000 and an explicit same-prime infinite tail. The full derivation and
the precise beta versus7/8 finite-avoidance distinction appear in the companion
note. This is additional arithmetic progress on paper; no new formal
qualification is assigned from it. The stronger7/8 constant49/1000 above
continues to use only the separately checked classical Montgomery route.
The wider disks also cover every site with beta<=Re rho<1, so the companion
note proves the same1/10 bound for the entire actual signed residue mass in
that strip, not only its boundary. This remains an unweighted coefficient
estimate and does not remove any nonzero residue from the strip.

More fundamentally, a small weighted high-zero tail at7/8 is enough only
because hNV removes all exponents above that endpoint. At beta<7/8, an
uncancelled actual residue at Re rho>beta has the growing normalized factor
x^(Re rho-beta). A small coefficient, however small at a fixed height, does
not control it for every large x. Natural-order quantization supplies no
height-independent lower gap: the scale is1/(3840|rho(1-rho)|), which tends
to zero at large height.

Thus(11) cannot be interpreted as exact all-height avoidance or cancellation.
Using the desired full S2 supplier to deduce fixed-modulus nonvanishing and
then feeding that nonvanishing into the selection argument would be circular.
The restricted endpoint has been advanced, and polynomial-height avoidance
now reaches each fixed exponent above1/2 on paper. The original all-beta
S2.04 and its independent nonvanishing-strength obligations remain open.

## 7. Exact external references and formal inputs still missing

1. H.L.Montgomery, *Zeros of L-functions*, Invent.Math.8(1969),346--354,
   Theorem1, equation(4), DOI10.1007/BF01404638.
   [Publisher](https://link.springer.com/article/10.1007/BF01404638),
   [full primary-paper translation](https://www.mathnet.ru/eng/mat564).
   Its uniform statement is also explicitly given in S.Inoue,
   *Some explicit formulas for partial sums of Mobius functions*,
   JTNB33(2021),273--315, Lemma1, p282
   ([author article](https://www.numdam.org/item/JTNB_2021__33_2_273_0.pdf)).
2. D.J.Platt, *Numerical Computations Concerning the GRH*,
   Math.Comp.85(2016),3009--3027, DOI10.1090/mcom/3077.
   [2013 author version](https://arxiv.org/pdf/1305.3087), Theorem7.1;
   Theorem3.2 specifies the symmetric zero count including ordinate zero.
3. D.Platt and T.Trudgian, *The Riemann hypothesis is true up to3*10^12*,
   [author record](https://arxiv.org/abs/2004.09765),
   DOI10.1112/blms.12460. Only its finite-height zeta verification is used.
4. Pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`,
   `Mathlib/NumberTheory/LSeries/PrimesInAP.lean`,
   `ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div`.
   This supplies the selection contradiction without APVK.

The narrow missing formal density estimate is the actual bad-prime count(10),
with its conductor witness mapping. Formalizing all of Montgomery's theory is
not logically required, but that substantive uniform estimate must be proved;
it must not be added as an axiom or relabelled as the old fixed-height lemma.
The finite verification must likewise be represented by an authenticated
certificate or independently proved numerical theorem before this paper
supplier can become a Lean supplier. These are concrete remaining formal
inputs, distinct from the original all-height mathematical gap near1/2.


---

# Part II — full boundary-frequency theorem and proof

# R3-07 follow-up: actual boundary-frequency theorem

Status: complete mathematical derivation below. The canonical `BoundaryCesaro.lean` module passed fresh Lean 4.35.0 elaboration. The canonical generic PSD module contains complete source, but its final two local repairs remain unconfirmed because the last run timed out under measured paging pressure. The actual normalized-prime-error and actual PSD roots have complete proposed source bodies and remain UNCOMPILED. Neither actual root is admitted or independently qualified. Literal coefficient limits have not been added as hypotheses to either actual expected theorem.

## Theorem A — actual signed Cesàro extraction

Fix an allowed prime d. Assume `SevenEighthsNonvanishing`, with exactly its existing all-moduli, strict-real-part definition. Put θ=7/8 and M=18480. For each actual occurrence j in `PrimeErrorZeroOccurrence d`, let

\[
\rho_j=\operatorname{primeErrorZero}(d,j),\qquad
a_j=\frac{\operatorname{primeErrorZeroWeight}(d,j)}{\rho_j(\rho_j-1)}.
\]

An untwisted occurrence has weight −1/3840 and a twisted occurrence has weight +1/3840. No absolute value is taken before grouping occurrences at the same complex point. Define

\[
F_d(t)=e^{t/8}\operatorname{primeError}(d,18480,e^t).
\]

Then, for every real τ,

\[
\lim_{L\to\infty}\frac1L\int_0^L F_d(t)e^{-i\tau t}\,dt
=r_d(\theta+i\tau),
\]

where the actual residue, including common zeros and multiplicity, is

\[
r_d(\rho)=\frac{U(\rho)-V_d(\rho)}{3840\rho(1-\rho)}.
\]

Here U and V are the total natural analytic orders of the untwisted and quadratically twisted entire L-functions respectively, summed over all 3840 characters. The subtraction is in the complex numbers after casting, not truncated natural subtraction. At ρ=θ+iτ neither ρ=0 nor ρ=1 occurs.

### Proof

The existing actual band-finiteness theorem gives a countable occurrence type: send j to `(floor |Im ρ_j|, j)` in the countable disjoint union of its finite bands. This avoids introducing a countability assumption on an arbitrary function on the real axis. The actual absolute-convergence theorem supplies

\[
\sum_j |a_j|<\infty.
\]

Let J₌ be the subtype of occurrences with Re ρ_j=θ and J₍ the subtype with Re ρ_j<θ. The retained nonvanishing premise excludes every actual occurrence with Re ρ_j>θ. Therefore the exact centered formula splits into those two subtypes and the original lower contour. For t≥0 it gives

\[
F_d(t)=\sum_{j\in J_=}a_j e^{i\operatorname{Im}(\rho_j)t}+E_d(t).
\]

The boundary equality follows by writing the positive-real-base complex power as

\[
e^{t/8}(e^t)^{\rho_j-1}=e^{(\rho_j-7/8)t}
=e^{i\operatorname{Im}(\rho_j)t}
\]

when Re ρ_j=7/8. The original contour estimate has exponent 1/16−1; its normalized exponent is 1/16−7/8=−13/16. The strict-left residue estimate gives E_d(t)→0 with no uniform gap between Re ρ_j and θ. This step uses the existing summable strict-location argument; it does not replace it by an eighth-power tail or assume a common exponent gap.

The boundary series is uniformly absolutely convergent on all real t because |e^{iωt}|=1 and the actual coefficients are ℓ¹. It is consequently continuous and bounded, and its interval integrals can be exchanged with the countable sum. Exact integration gives, for ω≠0 and L>0,

\[
\frac1L\int_0^Le^{i\omega t}\,dt
=\frac{e^{i\omega L}-1}{i\omega L},\qquad
\left|\frac1L\int_0^Le^{i\omega t}\,dt\right|
\le\frac{2}{|\omega|L}.
\]

For ω=0 the average equals one. Every such average also has norm at most one. Dominated convergence for the ℓ¹ family therefore yields the sum of exactly the coefficients whose imaginary coordinate equals τ. Because their real coordinate is already θ, this is precisely the complete same-site occurrence sum at θ+iτ. The source theorem `primeError_occurrences_at` identifies that finite character/multiplicity sum with `weightedResidue d (θ+iτ)`. No termwise matching of zeros between different characters is used.

The actual F_d is locally integrable on [0,∞): the source `weightedRamp_continuousOn` gives continuity on every compact positive x-interval, dividing by x recovers primeError there, and composition with exp and multiplication by exp(t/8) preserve compact continuity. Thus E_d is locally integrable too. A locally integrable error tending to zero has vanishing modulated Cesàro average: split [0,L] at one fixed A after which |E_d|≤ε, bound the compact initial integral divided by L, and let L→∞ followed by ε→0. This proves the claimed actual extraction.

## Theorem B — conjugate symmetry and the finite signed PSD restriction

Retain the hypotheses of Theorem A, and suppose that for this same d

\[
\operatorname{primeError}(d,18480,x)\le x^{-1/8}
\quad\text{for all sufficiently large }x.
\]

Then for every τ,

\[
r_d(\theta-i\tau)=\overline{r_d(\theta+i\tau)}.
\]

For any n≥0 and any distinct real frequencies λ₁,…,λₙ, the matrix

\[
H^d_{ij}=\delta_{ij}-r_d\bigl(\theta+i(\lambda_i-\lambda_j)\bigr)
\]

is Hermitian positive semidefinite.

### Proof

F_d is real-valued. Conjugating its literal Cesàro average at τ gives its average at −τ. Applying Theorem A and uniqueness of limits gives conjugate symmetry, including reality at τ=0. This proves the symmetry from the actual real source without inserting an independent character-conjugation or zero-pairing axiom.

For arbitrary complex z₁,…,zₙ set P(t)=Σⱼzⱼe^{iλⱼt}. The given one-sided upper gives F_d(t)≤1 eventually. The function

\[
(1-F_d(t))|P(t)|^2
\]

is locally integrable and eventually nonnegative. Its initial compact integral divided by L tends to zero, so any limit of its Cesàro averages is nonnegative. Finite expansion of P, Theorem A, and the zero-frequency case of the exponential average give that limit as

\[
\sum_{i,j}\overline{z_i}z_j\left[\delta_{ij}
-r_d\bigl(\theta+i(\lambda_i-\lambda_j)\bigr)\right].
\]

Distinctness is used exactly to turn the constant-function average at λ_i−λ_j into δ_ij. The sign of the difference follows from
\(\overline{e^{i\lambda_i t}}e^{i\lambda_jt}=e^{-i(\lambda_i-\lambda_j)t}\).
Hence z*Hᵈz≥0 for every z, with the already proved Hermitian symmetry.

This argument only uses an eventual **upper**. It does not silently replace it by an absolute estimate. No endpoint supplier, allowed-prime choice, or boundary cancellation is obtained from PSD.

## Theorem C — exact finite-height transport to the untwisted matrix

Suppose in addition that d satisfies `TwistsAvoid d (7/8) T`, where T≥maxᵢⱼ|λ_i−λ_j|. The definition of this original predicate has the non-strict real threshold 7/8≤Re s. Every twisted order at each matrix-entry point is therefore zero. Thus Theorem B becomes

\[
\left(\delta_{ij}-
\frac{U(\theta+i(\lambda_i-\lambda_j))}
{3840\,[\theta+i(\lambda_i-\lambda_j)]
[1-\theta-i(\lambda_i-\lambda_j)]}\right)_{ij}\succeq0.
\]

If the original selected endpoint exists separately for every finite T, fix the finite matrix first, then its maximum height, then select d. The same d governs the entire matrix. It disappears only after the actual avoidance identity is applied to every matrix entry. Different matrices may invoke different primes; this is not a fixed-prime all-height avoidance proof.

The principal character remains included in U. The actual primitive-character transfer applies in the open right half-plane away from 1, so deleting imprimitive Euler factors introduces no additional zero at these boundary points. No principal-character exception is removed from `SevenEighthsNonvanishing`.

## Exact formalization boundary

`BoundaryCesaro.lean` freshly compiles the elementary exponential mean, interval-integral/sum exchange, ℓ¹ coefficient extraction, and vanishing-error Cesàro limit (canonical source SHA-256 `5734102159db246cf0a858f06ace985e6e35f760898d19a1c1222430bd50bd55`). `BoundaryFrequencyPSD.lean` supplies the draft finite Gram positivity and conjugate symmetry **from literal extracted means**. These generic roots do not by themselves establish the actual expected declarations. `ActualBoundaryFrequency.lean` now contains the complete proposed bridge: actual occurrence countability, exact coefficient-fibre identity, normalized centered formula minus boundary series tending to zero, local integrability from `weightedRamp`, and the two literal actual roots. The actual roots add neither a mean nor a PSD hypothesis. The mathematical connection is proved explicitly above. `ExpectedBoundaryFrequency.lean` freezes those full actual targets. They remain unqualified until the proposed connection and complete dependency cone are elaborated; the existence of complete source bodies is not compiler evidence.

No assertion here closes S2.04. The parameter is θ=7/8 throughout; exponents approaching 1/2 require a separate arithmetic mechanism.

## Consequence of the new actual signed-mass estimate

Suppose the follow-up arithmetic argument supplies one fixed allowed d with

\[
A_d=\sum_{\tau\in\mathbb R}|r_d(\theta+i\tau)|<1/20.
\]

Retain `SevenEighthsNonvanishing` when obtaining conjugate symmetry from Theorem A. For any finite distinct frequencies, put R_ij=r_d(θ+i(λ_i−λ_j)). The map j↦λ_i−λ_j is injective for each fixed i, so every absolute row sum is at most A_d. Conjugate symmetry gives the same column bound. For every vector z,

\[
\begin{aligned}
z^*Rz
&\le\sum_{i,j}|R_{ij}|\,|z_i|\,|z_j|\\
&\le\frac12\sum_{i,j}|R_{ij}|(|z_i|^2+|z_j|^2)\\
&\le A_d\sum_i|z_i|^2.
\end{aligned}
\]

Consequently H=I−R≥(1−A_d)I≥(19/20)I in every finite dimension. This is a dimension-independent positive margin supplied by the actual mass estimate. It is stronger than merely extracting necessary PSD from an eventual upper, and uses the same fixed d. It is a mathematical consequence of that separately stated arithmetic estimate, not an additional checked Lean root in this delivery.


---

# Part III — fixed complex twists, near-half avoidance and actual strip mass

# Fixed complex characters and growing-height quadratic-twist avoidance

**Date:** 2026-12-10. **Status:** DERIVED mathematical corollary from the cited primary proofs; no Lean theorem, admission, or build receipt. This note does not modify the frozen boundary-frequency sources or establish all-height avoidance. The original signed-residue argument can continue to use its separately documented all-character density estimate.

## 1. Result and precise scope

Fix a primitive Dirichlet character \(\xi\) of conductor \(f\), possibly nonreal. Let \(\eta\) range over primitive quadratic characters of conductor \(q\asymp Q\) with \((q,f)=1\). Then \(\xi\eta\) is primitive of conductor \(fq\). The following bound follows by the coefficient substitution and moment argument given below:

\[
\boxed{\quad
\sum_{\substack{\eta\text{ primitive quadratic}\\
 q\asymp Q,\ (q,f)=1}}
 N(\beta,T,\xi\eta)
 \ll_{\xi,\beta,\varepsilon}
 (QT)^\varepsilon
 (Q^3T^4)^{(1-\beta)/(2-\beta)},
 \quad \tfrac12<\beta<1,\quad Q,T\ge2.
\quad}
\tag{D}
\]

Here \(N\) counts zeros in \(\Re s\ge\beta\), \(|\Im s|\le T\), as in Corrigan–Zhao. Real zeros are included. A finite collection of fixed characters may be summed with constants depending on that collection. The statement concerns every fixed \(\beta>1/2\); no uniformity of constants as \(\beta\downarrow1/2\) is asserted.

The displayed statement is a **derived fixed-twist corollary**, not the literal statement of Corrigan–Zhao's Theorem 1.4 or Heath-Brown's Theorem 2. Those named theorems concern real/quadratic characters. The proof below identifies the transformations that justify using their arguments for a fixed complex character.

For primes \(d\asymp X\), put \(T=X^a\). The power of \(X\) in (D), before the arbitrarily small epsilon loss, is

\[
e(\beta,a)=\frac{(3+4a)(1-\beta)}{2-\beta}.
\]

Consequently \(e(\beta,a)<1\) whenever

\[
\boxed{\qquad
0<a<\frac{2\beta-1}{4(1-\beta)}.
\qquad}
\tag{H}
\]

This interval is nonempty for **every** fixed \(\beta>1/2\). Choosing epsilon small enough absorbs its loss into the strict power saving. The number of bad primes is then \(O(X^{1-\delta})\) for some \(\delta>0\). On a dyadic block use \(T=(2X)^a\), so the estimated bad set contains every prime whose twist fails below its own height \(d^a\). Its total contribution to the logarithmically weighted reciprocal sum is bounded by

\[
\sum_{k\ge1} O\!\left((k+1)2^{-k\delta}\right)<\infty.
\]

The original arithmetic input is precisely the divergence of \(\sum_{d\text{ allowed}}\log(d)/d\). It follows that infinitely many allowed primes remain good for the whole fixed finite collection through their height \(d^a\). Given an original finite height \(T_0\), choose one with \(d^a\ge T_0\). The selected prime governs this whole rectangle. No asymptotic count of primes in the allowed class is required.

For a character originally presented modulo \(M=18480\), first pass to its inducing primitive character \(\xi\), of conductor dividing \(M\). For a prime \(d\nmid M\), the twist has primitive conductor \(fd\). The extra Euler factors of an imprimitive presentation have zeros on \(\Re s=0\), so they do not change the region in (D). Summing over the finite original collection is therefore legitimate. The proof does not require the base characters to be real.

## 2. Primary sources

1. D. R. Heath-Brown, **A mean value estimate for real character sums**, *Acta Arithmetica* 72 (1995), 235–275. [Original journal PDF](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=1). Use Corollary 1, printed p. 237; Corollary 3 and the upper bound in Theorem 2, printed p. 238; and the upper-bound proof in section 10, printed pp. 268–269, equations (26)–(27). The later asymptotic evaluation in that section is not needed.

2. C. C. Corrigan and L. Zhao, **Zero density theorems for families of Dirichlet L-functions**, *Bulletin of the Australian Mathematical Society* 108 (2023), 224–235. [Author PDF](https://web.maths.unsw.edu.au/~ccorrigan/pp002.pdf), [published article](https://doi.org/10.1017/S0004972722001617). The arbitrary-family detection argument is in section 2; the relevant quadratic proof is section 4, equations (4.2)–(4.5), followed by its parameter choice. Theorem 1.4 prints the corresponding pure-quadratic bound.

3. C. C. Corrigan, **A note on the zeros of L-functions associated to fixed-order Dirichlet characters**. [Author PDF](https://web.maths.unsw.edu.au/~ccorrigan/nn002.pdf), [published article](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/abs/note-on-the-zeros-of-lfunctions-associated-to-fixedorder-dirichlet-characters/0193F5CC46CC7F06787B0854B7FD88D6). Lemma 3.3 supplies a second, shorter route to the range \(\beta>5/8\). Its equation (4.5) gives a separate bound valid for all primitive characters, discussed in section 5 below.

## 3. The fixed complex coefficient is retained in both sieve bounds

Let \(\mathcal Q(Q)\) be the quadratic family in section 1. Heath-Brown's two relevant estimates allow **arbitrary complex coefficients**. Substitute

\[
b_n=a_n\xi(n).
\]

Since \(|\xi(n)|\le1\), Corollary 1 immediately yields

\[
\sum_{\eta\in\mathcal Q(Q)}
\left|\sum_{n\le N}\mu(n)^2a_n(\xi\eta)(n)\right|^2
\ll_{\varepsilon}(QN)^\varepsilon(Q+N)
\sum_{n\le N}\mu(n)^2|a_n|^2.
\tag{S1}
\]

Corollary 3 similarly yields the unrestricted-polynomial estimate

\[
\sum_{\eta\in\mathcal Q(Q)}
\left|\sum_{n\le N}a_n(\xi\eta)(n)\right|^2
\ll_{\varepsilon}(QN)^\varepsilon N(Q+N)
\max_{n\le N}|a_n|^2.
\tag{S3}
\]

Subfamilies and the restriction \((q,f)=1\) only decrease these nonnegative sums. Replacing \(Q\) by the full conductor scale \(fQ\) changes a constant depending on the fixed \(f\).

In particular, the factor \(\xi(\ell^2)\) is still present whenever an integer contains a square factor. It was included in \(b_n\) before the estimate was applied. No step replaces it by one. An unrestricted quadratic large sieve with the squarefree right-hand side would be false; (S3), with its stated supremum bound, is the estimate used for unrestricted coefficients.

## 4. Fourth moment and zero detection

For clarity, close the family under conjugation by including both \(\xi\eta\) and \(\bar\xi\eta\), counting duplicates at most twice. Let

\[
S_\sigma(Q,t)=\sum_{\psi\in\mathcal F_\xi(Q)}|L(\sigma+it,\psi)|^4,
\qquad R=Q(1+|t|).
\]

Every member is a nonprincipal primitive character once \(Q\) is large. Its conductor is comparable to \(fQ\). We now verify the upper-moment argument, including its functional-equation step, for this family.

For \(0<\alpha<\sigma<1\), Mellin inversion and a contour shift give

\[
L(s,\psi)^2
=\sum_{n\ge1}\tau(n)\psi(n)n^{-s}e^{-n/U}
-\frac1{2\pi i}\int_{(\alpha)}
 L(w,\psi)^2\Gamma(w-s)U^{w-s}\,dw.
\tag{M1}
\]

This identity is valid for complex characters. On a dyadic block \(n\asymp N\), (S3), the divisor bound, and \(\Re s=\sigma\) give

\[
\sum_\psi\left|\sum_{n\asymp N}
\tau(n)\psi(n)n^{-s}e^{-n/U}\right|^2
\ll_{f,\varepsilon}(QN)^\varepsilon
 (Q+N)N^{1-2\sigma}e^{-2N/U}.
\]

Dyadic summation and Cauchy–Schwarz therefore bound the polynomial term by

\[
\ll_{f,\sigma,\varepsilon}(RU)^\varepsilon
\{Q+U^{2-2\sigma}\},\qquad \sigma\ge\tfrac12.
\tag{M2}
\]

The primitive functional equation sends \((\psi,\alpha+iv)\) to \((\bar\psi,1-\alpha-iv)\); its root number has absolute value one. Conjugate closure, and the identity \(L(\bar s,\bar\psi)=\overline{L(s,\psi)}\), make the reflected sum the same family. Its conductor factor is bounded by

\[
(fQ(1+|v|))^{2-4\alpha}.
\]

Together with the decay of \(\Gamma(w-s)\), this reproduces the following recurrence. If \(\nu(\sigma)\) denotes the infimum of **nonnegative** admissible exponents in

\[
S_\sigma(Q,t)\ll
\{Q+R^{2-2\sigma}\}R^{\nu(\sigma)+\varepsilon},
\]

then (M1)–(M2) imply

\[
S_\sigma(Q,t)\ll_{f,\sigma,\alpha,\varepsilon}(RU)^\varepsilon
\left\{Q+U^{2-2\sigma}
+U^{2(\alpha-\sigma)}R^{2-4\alpha}
  (Q+R^{2\alpha})R^{\nu(1-\alpha)+\varepsilon}\right\}.
\tag{M3}
\]

Ordinary convexity makes the set of admissible exponents nonempty, and its nonnegative restriction bounds the infimum below by zero. No lower moment estimate is required. For \(\sigma>1/2\), choose \(\alpha=1-\sigma\) and \(U=R^{1+\delta}\). Since epsilon is arbitrary, (M3) gives

\[
\nu(\sigma)\le
\max\{\delta,\nu(\sigma)-(4\sigma-2)\delta\}.
\]

For every positive \(\delta\), this forces \(\nu(\sigma)\le\delta\), hence \(\nu(\sigma)\le0\). At \(\sigma=1/2\), use \(\alpha=1/2-\varepsilon_0\), the bound just proved at \(1-\alpha>1/2\), and \(U=R\). Taking \(\varepsilon_0\) sufficiently small yields

\[
\boxed{\quad
S_{1/2}(Q,t)\ll_{f,\varepsilon}R^{1+\varepsilon}.
\quad}
\tag{M4}
\]

All operations above are upper bounds. The arithmetic input was (S3); the later real-character diagonal asymptotic in Heath-Brown's paper has not been used. Thus (M4) does not assume reality of \(\xi\), any nonvanishing conclusion, or a zero-free region.

We can now apply the arbitrary-family zero-detection argument of Corrigan–Zhao. Its first part uses (S3); its mollifier has coefficients \(\mu(n)\), so its second part uses (S1). Translating an ordinate interval introduces unit phases in the polynomial coefficients, which (S1) and (S3) allow. Thus a centered interval, including ordinate zero, is covered; no real zero is discarded. Integrating (M4) over \([-T,T]\) gives the needed fourth moment \(\ll Q T^2(QT)^\varepsilon\). With auxiliary parameters \(X_0,Y\), the argument in their section 4 therefore gives

\[
\sum_\psi N(\beta,T,\psi)
\ll_{f,\beta,\varepsilon}(QT)^\varepsilon
\left\{
(QT^2)^{1/3}(QT+X_0)^{2/3}
Y^{\frac23(1-2\beta)}
+QT X_0^{1-2\beta}+Y^{2-2\beta}
\right\}.
\tag{Z}
\]

Choose

\[
X_0=QT,\qquad
Y=(Q^3T^4)^{1/[2(2-\beta)]}.
\]

For \(\beta\ge1/2\), these parameters satisfy \(Y\ge X_0\), and their powers remain bounded as \(\beta\) ranges in \([1/2,1)\). The first and third terms of (Z) balance; the second is smaller. Dropping the conjugate half of the family proves (D). This supplies the explicit transformations behind the fixed complex twist corollary.

## 5. Shorter routes and their limits

There are useful independently checkable intermediate routes:

* **Transferred squarefree sieve plus Weyl bound.** Corrigan's arbitrary-family Lemma 3.3, (S1) and its hybrid form \(\Delta(Q,T,N)\ll QT+N\), and the Weyl bound for every primitive character give
  \[
  \sum_\eta N(\beta,T,\xi\eta)
  \ll_{f,\varepsilon}(QT)^{\frac83(1-\beta)+\varepsilon}.
  \]
  This yields polynomial-height avoidance for \(\beta>5/8\), with
  \(0<a<(8\beta-5)/(8(1-\beta))\). It already improves the generic range, but does not approach every exponent above one half.

* **Universal Weyl-based density.** Corrigan's equation (4.5), not only the fixed-order specializations, yields the term
  \[
  (QT)^\varepsilon(Q^8T^5)^{(1-\beta)/(6\beta-3)}
  \]
  for all primitive characters. Comparing this larger family with the allowed primes gives \(\beta>11/14\) and
  \(0<a<(14\beta-11)/(5(1-\beta))\). The order-dividing-60 observation for characters modulo 18480 is valid but unnecessary for this term. At \(\beta=7/8\), this route permits \(a<2\); the near-half usefulness comes from (D), not from this universal term.

These are mathematical derivations from primary literature, separate from the formal project and its admission policy. No advertised bound in this note has been introduced as a Lean axiom.

## 6. What remains unresolved

The result supplies one allowed prime for each growing finite height. As the chosen height increases, the selected prime can change. A density bound containing a positive power of \(T\) does not show that one prime works at every height.

Nor does a small absolute coefficient tail alone remove zeros strictly to the right of a target boundary: for a fixed prime, a nonzero coefficient at \(\Re\rho>\beta\) contributes a factor growing like \(x^{\Re\rho-\beta}\). For uniform estimates over arbitrarily large \(x\), those coefficients must vanish or satisfy an exact cancellation theorem. Assuming that all such residues are absent would insert the missing nonvanishing/cancellation conclusion into the argument.

Accordingly, **SevenEighthsNonvanishing remains an explicit premise wherever the actual endpoint/Cesaro receiver uses it**. This literature-based growing-height selector does not establish that premise, a corresponding nonvanishing premise at \(\beta\downarrow1/2\), all-height fixed-prime avoidance, RH, S2.04, or the independent supplier. Its contribution is a justified mechanism for simultaneous finite avoidance at polynomial heights for the actual fixed complex-character twist family, at every fixed exponent above one half.

## 7. Uniform actual signed boundary mass below one tenth

**Status: DERIVED ON PAPER; no Lean qualification.** Combining (D) with a slightly wider Jensen window strengthens the preceding selector to a bound on the actual grouped residue mass for every fixed boundary \(1/2<\beta<1\). This section uses the finite verification and elementary analytic bounds recorded in the accompanying `SIGNED_BOUNDARY_RESEARCH.md`; the radius change and the resulting constants are given explicitly here.

### Actual coefficient and quantifiers

Keep \(M=18480\) and \(\varphi(M)=3840\). Let \(U(\rho)\) and \(V_d(\rho)\) be the actual sums of natural analytic orders over the untwisted characters modulo \(M\) and their quadratic twists by \(d\). At \(\rho=\beta+i\tau\), retain the coefficient

\[
r_{d,\beta}(\tau)
=\frac{U(\beta+i\tau)-V_d(\beta+i\tau)}
 {3840\bigl[\beta(1-\beta)+\tau^2+i(1-2\beta)\tau\bigr]}.
\tag{R}
\]

This is the original signed occurrence sum: untwisted occurrences have weight \(-1/3840\), twisted occurrences \(+1/3840\), and occurrence denominator \(\rho(\rho-1)\). Grouping gives (R), with denominator \(\rho(1-\rho)\). The norm is taken **after** the signed numerator is grouped. Conjugation of the character family gives
\(r_{d,\beta}(-\tau)=\overline{r_{d,\beta}(\tau)}\).

Define the full actual boundary mass by

\[
A_{d,\beta}=\sum_{\tau\in\mathbb R}|r_{d,\beta}(\tau)|.
\]

The claimed quantifiers are: for every fixed \(\beta\in(1/2,1)\), every finite \(T\ge0\), and every lower size bound \(B\), there is an allowed prime \(d>B\) such that

\[
\operatorname{TwistsAvoid}(d,\beta,T),\qquad
\boxed{A_{d,\beta}<\frac1{10}}.
\tag{B}
\]

For the requested near-half range \(\beta\le7/8\), this avoidance also implies the original finite-height requirement at \(7/8\). For \(\beta>7/8\), that implication is unavailable. To require the original rectangle as well, apply the selector at \(\beta_0=\min\{\beta,7/8\}\), choosing \(a\) below the bound (H) for \(\beta_0\). Its prime simultaneously avoids the \(\beta\) and \(7/8\) rectangles; the mass bound below is unchanged.

Alternatively, retain any exponent \(a\) allowed by (H) for the original
\(\beta>7/8\), and add failure of the fixed-height \(7/8,T\) rectangle to
the bad-prime set. By (D) at \(7/8\), that extra set also has a summable
\(\sum\log d/d\). Its union with the growing-height bad set still leaves
cofinally many allowed primes. This keeps the full exponent range in (H)
when both finite rectangles are requested.

### A uniform explicit tail

For \(n\ge5\), use centers \(2\pm i(n+1/2)\), scale \(19/10\), inner radius \(17/20\), and outer radius \(19/20\). A point on any of the boundaries under consideration with \(n\le|\tau|<n+1\) lies inside the corresponding inner disc, because

\[
(2-\beta)^2+\frac14\le\frac52
<\left(\frac{323}{200}\right)^2,
\qquad
\left(\frac{323}{200}\right)^2-\frac52
=\frac{4329}{40000}>0.
\]

The outer physical radius remains \(361/200\). Its real part is at least \(39/200>0.15\), and its imaginary part satisfies \(|\Im s|+3<n+6\). The existing normalized analytic bound is therefore still \(24q(n+6)\) for a character of level \(q\). The high discs also remain away from the zeta pole. Jensen now uses the radius ratio \(19/17\), so the total multiplicity in the positive and negative windows is at most

\[
\frac{2\log(24q(n+6))}{\log(19/17)}.
\]

For \(\rho=\beta+i\tau\),
\(|\rho(1-\rho)|=|\rho|\,|1-\rho|\ge\tau^2\).
The same discrete logarithmic telescoping inequality as in `SIGNED_BOUNDARY_RESEARCH.md` therefore proves, for every integer \(N\ge5\),

\[
\sum_{\substack{\Re\rho=\beta\\|\Im\rho|\ge N}}
\frac{\operatorname{ord}_{\rho}(\widetilde L_\chi)}
 {|\rho(1-\rho)|}
\le
\boxed{\widetilde E(q,N)
:=\frac{2\{\log(24q(N+5))+1\}}
 {(N-1)\log(19/17)}}.
\tag{E}
\]

This bound is uniform in the boundary \(\beta\in(1/2,1)\). Primitive reduction is valid throughout this open strip; its conductor is at most the level \(q\). Averaging over the \(3840\) characters cancels the exact normalization in (R).

### Certified finite part and one selected prime

[Platt's finite GRH verification](https://arxiv.org/pdf/1305.3087), Theorem 7.1, covers primitive conductors \(q\le400000\) to a height at least \(10^8/q\). Its symmetric count includes real zeros. Thus the nonprincipal primitive ancestors of the characters modulo \(18480\) have no zeros with \(\Re\rho>1/2\), \(|\Im\rho|<5000\). The conductor-one case follows from the [Platt–Trudgian zeta verification](https://arxiv.org/abs/2004.09765), conjugation for negative heights, and the elementary eta-series argument on the real interval \((0,1)\). These are external published computation theorems; their certificates were not replayed or formalized in this lane.

Consequently \(U(\beta+i\tau)=0\) whenever \(|\tau|<5000\). From (E), the averaged full untwisted boundary mass satisfies

\[
A_{U,\beta}\le\widetilde E(M,5000)
<\frac{819}{9998}<\frac1{12}.
\tag{U}
\]

The rational comparison uses
\(\log(19/17)>1/9\) and
\(\log(24M\cdot5005)<87/4\), the latter logarithm having argument \(2219817600\). Hence the intermediate bound is exactly
\(2(91/4)\cdot9/4999=819/9998\).
The first logarithm inequality follows from the first positive term of
\(2\operatorname{atanh}(1/18)\); the second is certified by the positive exponential partial sum already recorded for the fixed-height tail.

Choose a positive \(a\) as in (H), using \(\beta_0\) instead if the original \(7/8\) rectangle is also required. Among the cofinal good allowed primes, choose one \(d>B\) sufficiently large that

\[
d^a\ge T,\qquad
N=\lfloor d^a\rfloor\ge5000,\qquad
\widetilde E(Md,N)<\frac1{60}.
\tag{P}
\]

The final inequality can be met by the explicit estimate, valid for \(d^a\ge5\),

\[
\widetilde E(Md,\lfloor d^a\rfloor)
\le\frac{4\{(1+a)\log d+\log(48M)+1\}}
 {\log(19/17)\,d^a}\longrightarrow0.
\tag{P1}
\]

Indeed \(N-1\ge d^a/2\) and \(N+5\le2d^a\) in that range.
For this very same prime, avoidance through \(d^a\) makes \(V_d(\rho)=0\) whenever \(\Re\rho\ge\beta\) and \(|\Im\rho|\le d^a\). Its entire twisted boundary mass is therefore bounded by \(\widetilde E(Md,N)\).

At the literal cutoff \(5000\), the signed finite part is exactly zero:

\[
\sum_{|\tau|<5000}|r_{d,\beta}(\tau)|=0.
\]

The complementary infinite tail includes equality at the cutoff and obeys

\[
\begin{aligned}
A_{d,\beta}
&=\sum_{|\tau|\ge5000}|r_{d,\beta}(\tau)|\\
&\le\widetilde E(M,5000)+\widetilde E(Md,N)\\
&<\frac1{12}+\frac1{60}=\frac1{10}.
\end{aligned}
\tag{S}
\]

The intermediate twisted interval \(5000\le|\tau|<N\) contributes zero by the same prime's avoidance. These different family cutoffs do not select different primes. The inequality \(|U-V_d|\le U+V_d\) bounds the actual signed coefficient and retains every possible cancellation in its definition.

### A stronger unweighted observation and the remaining obstruction

The enlarged inner discs in fact contain all points with \(\beta\le\Re\rho<1\) in each height band. Thus, writing
\(r_d(\rho)=(U(\rho)-V_d(\rho))/(3840\rho(1-\rho))\)
for the actual grouped residue at any such point, the same selected prime satisfies the stronger corollary

\[
\boxed{\quad
\sum_{\beta\le\Re\rho<1}|r_d(\rho)|
\le\widetilde E(M,5000)+\widetilde E(Md,N)
<\frac1{10}.
\quad}
\tag{RS}
\]

The point \(\rho=1\) is explicitly excluded by this strip. Its finite contribution is exactly
\[
\sum_{\substack{\beta\le\Re\rho<1\\|\Im\rho|<5000}}
|r_d(\rho)|=0.
\]
To prove (RS), sum the actual orders over the whole strip inside each Jensen disc, use \(|\rho(1-\rho)|\ge|\Im\rho|^2\), and apply the same telescoping bound. The finite verification and selected avoidance cover the corresponding whole strip below their cutoffs. The interval between the two cutoffs is again paid by the same prime's exact twist avoidance. This remains an **unweighted** coefficient norm bound.

Neither the line bound nor this stronger unweighted strip bound controls the full normalized prime-error expression at exponent \(\beta\). A remaining coefficient at \(\Re\rho>\beta\) is multiplied by \(x^{\Re\rho-\beta}\). Its small unweighted norm does not prevent growth for arbitrarily large \(x\). No all-height avoidance, exact right-side cancellation, or \(\beta\)-nonvanishing premise has been deduced. **SevenEighthsNonvanishing remains explicit in the existing endpoint receiver; (B) is a paper arithmetic mass result, not S2.04 or a full error estimate.**
