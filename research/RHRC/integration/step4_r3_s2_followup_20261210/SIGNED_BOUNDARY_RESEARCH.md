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
