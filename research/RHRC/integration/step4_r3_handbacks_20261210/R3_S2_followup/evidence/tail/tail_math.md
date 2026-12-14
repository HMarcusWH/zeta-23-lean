# R3-07 follow-up: explicit actual boundary tails

## Status and scope

This note gives a complete paper derivation of an explicit tail bound for the actual character orders and the actual grouped signed residue. It also audits the new selected-prime mechanism proposed by the root investigator. The Lean candidate `Zeta23/Step4Compression/Weighted/S2/SignedBoundaryTail.lean` implements the two literal expected tail statements. Its actual arithmetic dependency cone has not been compiled in this follow-up. The separately extracted elementary logarithmic summation helper passed stock Lean in3.98 seconds. Its unchanged proof bodies were promoted into LogTailBound.lean. The fresh canonical retrospective fixture was killed by signal-9 after151 seconds under severe paging, with an empty log and no source diagnostic. Fixture-first ordering therefore leaves the canonical candidate and consumer NOT_RUN. The prototype pass does not qualify the promoted module or the actual tail source.

The statements below do not assume `SevenEighthsNonvanishing`. That premise remains necessary for the existing centered-formula endpoint receiver. No tail estimate in this note proves S2.04 at all exponents above one half.

## 1. Actual objects and denominators

Put M=18480, phi(M)=3840, and theta=7/8. For an actual prime d and a site rho in the open critical strip, the source defines

\[
r_d(\rho)=\frac{U(\rho)-V_d(\rho)}{3840\rho(1-\rho)},
\]

where U and V are the sums of natural analytic orders over all characters modulo M, with V using their actual quadratic twists. Subtraction is in the complex numbers, after casting the orders. In the occurrence formula an untwisted occurrence has weight -1/3840 and a twisted occurrence +1/3840, with denominator rho(rho-1); these signs reproduce precisely the displayed residue.

For every positive ordinate cutoff N define

\[
A_d^{\ge N}=\sum_{\Re\rho=\theta,\ |\Im\rho|\ge N}|r_d(\rho)|.
\]

At a common site the signed numerator is retained before taking its norm. The bound below uses the valid inequality |U-V|<=U+V, and therefore may overestimate a residue that cancels. It never replaces r_d by a fictitious unsigned residue.

The source `order_entireL_eq_primitive` says that at Re rho>0, rho!=1, the analytic order of the actual entire character equals the analytic order of its primitive L-function. The removed Euler factors are analytic units there. The principal entire-function correction is also an analytic unit at every point on Re rho=7/8. The conductor divides the character level. A quadratic twist has level Md, not Md squared.

## 2. Boundary-window Jensen count

The existing local-count proof has explicit ingredients:

- For a nonprincipal character of level q and Re s>=0.15, |L(s,chi)|<=8q(|Im s|+3).
- At Re s=2, |L(s,chi)|>=1/3, including conductor one.
- For zeta, Re s>=0.15 and |s-1|>=1 give |zeta(s)|<=(20/3)(|Im s|+3).
- The Jensen zero-count tool gives the sum of orders in radius r at most log(B)/log(R/r) for a normalized analytic function with value 1 at the center and norm at most B on radius R.

For an integer n>=5 take the two centers

\[
c_+=2+i(n+1/2),\qquad c_-=2-i(n+1/2).
\]

Use the rescaling s=c+(19/10)w, inner radius r=13/20 and outer radius R=19/20. A boundary site with n<=|Im rho|<n+1 lies in the corresponding closed inner disc, since

\[
(2-7/8)^2+(1/2)^2=97/64<(247/200)^2
  =((19/10)(13/20))^2.
\]

This covers both integer endpoints safely: a site at absolute ordinate exactly n belongs to band n and the lower end of that band's closed window; the upper end is allowed in the Jensen upper bound even though the band itself is half open. The positive and negative bands are disjoint for n>=5.

The outer disc has physical radius 361/200=1.805, so its real part is at least 0.195, and |Im s|+3<=n+6. Normalize by L(c); its reciprocal norm is at most 3. Consequently the normalized function has bound 24q(n+6). For conductor one the zeta estimate gives the smaller 20(n+6), which is at most the same bound with q>=1. These high discs stay at distance greater than 1 from the zeta pole. Analyticity on a slightly larger disc also supplies the finite zero set used in Jensen.

Write L=log(19/13). One closed window therefore contributes at most log(24q(n+6))/L. The two signs together give

\[
\sum_{\substack{\Re\rho=7/8\\ n\le|\Im\rho|<n+1}}
\operatorname{ord}_{\rho}(\widetilde L_\chi)
\le \frac{2\log(24q(n+6))}{L}.
\tag{1}
\]

This differs from the original full-strip count: no factor-two reflection of a half-strip is required, and no nonexplicit count of low zeta zeros enters. The count concerns the actual multiplicities of any character, primitive or imprimitive, principal or nonprincipal. Primitive reduction only makes the logarithm smaller because the conductor is at most q.

## 3. Explicit tail without an improper-integral dependency

In band n both |rho| and |1-rho| are at least n. Hence the denominator norm is at least n squared, and (1) gives a coefficient mass bounded by

\[
\frac{2}{L}\frac{\log(24q(n+6))}{n^2}.
\]

The following elementary discrete estimate supplies the quantitative infinite tail. For A>=1 and real x>=5, set

\[
u_A(x)=\frac{\log(A(x+5))+1}{x-1}.
\]

Then

\[
\frac{\log(A(x+6))}{x^2}\le u_A(x)-u_A(x+1).
\tag{2}
\]

To check it, let a=log(A(x+5))>=0 and delta=log((x+6)/(x+5)). The elementary inequality log(1+t)<=t gives 0<=delta<=1/(x+5). After multiplying (2) by x squared times x-1, the required nonnegative expression is a+x-delta(x squared-1). Multiplying once more by x+5 writes it as

\[
a(x+5)+5x+1+(x^2-1)(1-\delta(x+5))\ge0.
\]

Finite telescoping yields, for every integer N>=5,

\[
\sum_{n\ge N}\frac{\log(A(n+6))}{n^2}
\le\frac{\log(A(N+5))+1}{N-1}.
\tag{3}
\]

There is no unknown convergence constant in (3). In Lean it is obtained by bounding every finite sum of nonnegative terms, so summability and the tsum bound follow together. Combining (1)--(3) proves the first public candidate:

\[
\boxed{\sum_{\substack{\Re\rho=7/8\\|\Im\rho|\ge N}}
\frac{\operatorname{ord}_{\rho}(\widetilde L_\chi)}{|\rho(1-\rho)|}
\le\frac{2}{L(N-1)}\{\log(24q(N+5))+1\}.}
\tag{4}
\]

The original absolute-convergence theorem already controls the full occurrence series. The new proof does not need its existential band constant: it bounds arbitrary finite subsets of the actual boundary sites directly.

## 4. Same-prime signed tail and finite split

Average (4) over the 3840 untwisted characters at level M and the 3840 actual twists at level Md. Divide by the actual totient normalization. The character count equals phi(M), so it cancels. The signed grouped tail is bounded by the sum of these two actual family tails:

\[
\boxed{A_d^{\ge N}\le D_d(N):=
\frac{2}{L(N-1)}\{2\log(24M(N+5))+\log d+2\}.}
\tag{5}
\]

This is the second public candidate. It holds for every prime d; no allowed-class or avoidance premise is required for the tail alone. The d in (5) is precisely the d in r_d. There is no family switch as N changes.

For a fixed allowed prime with the original finite-height avoidance `TwistsAvoid d (7/8) T`, any integer N<=T gives the exact split

\[
A_d=\sum_{\substack{\Re\rho=7/8\\|\Im\rho|<N}}
\frac{U(\rho)}{3840|\rho(1-\rho)|}
+A_d^{\ge N}.
\tag{6}
\]

The finite part is finite because each actual entire character has a finite zero set on a compact disk. It is an actual finite sum, not a numerically guessed zero list. Avoidance at the closed height T kills every twisted analytic order in that finite part. The complementary tail includes the equality |Im rho|=N, so no endpoint is dropped or counted twice.

A certificate for the finite contribution together with D_d(N)<1 minus that contribution would supply the boundary budget. Evaluating D at a prime does not certify its avoidance. For example D_9239(500) is approximately0.5236999237, but no finite-height twist-avoidance certificate for d=9239 was produced here. The other example prime46199 is also in the required residue class; its numerical tail likewise has no avoidance authority. The prime535919 is not in the S2 class and is omitted from the example certificate.

## 5. Quantitative untwisted boundary mass

Define the averaged full untwisted boundary mass

\[
A_U=\frac1{3840}\sum_\chi\sum_{\Re\rho=7/8}
\frac{\operatorname{ord}_{\rho}(\widetilde L_\chi)}{|\rho(1-\rho)|}.
\]

If the actual primitive characters of conductor dividing18480 have no boundary zeros below height5000, including the conductor-one zeta case, (4) gives

\[
A_U\le\frac{2(\log2219817600+1)}{4999\log(19/13)}<\frac3{125}=0.024.
\tag{7}
\]

The root investigator audited Platt's original2013 paper (`https://arxiv.org/pdf/1305.3087`): Theorem7.1 verifies GRH for primitive q<=400000 to height at least100000000/q, and Theorem3.2 uses a zero count including the real axis. Thus every nonprincipal primitive conductor dividing18480 is covered through height5000, since100000000/18480>5411. The root separately handles conductor-one zeta using a rigorous positive-height verification and the elementary nonvanishing of zeta on the real interval(0,1). These published computation theorems are external mathematical inputs; they have not been converted to Lean certificates in this lane.

The numerical inequality in (7) has a separate exact rational certificate:

- log(19/13)>777/2048, by the first two positive terms of2atanh(3/16).
- log2219817600<87/4, because the exponential series at87/4, truncated after degree26, already exceeds2219817600. All discarded terms are positive.
- Therefore the right side of (7) is less than13312/554889, and
  3/125-13312/554889=667/69361125>0.

The analogous cutoff500 gives the exact bound27648/129241<107/500=0.214. Full rational numerators, denominators, positive remainders and source identities are in `tail_numeric_certificate.json` and `tail_source_identities.json`. The rational script does not check Platt's theorem or qualify Lean source.

## 6. Audit of the new growing-height selection mechanism

The root proposes using the classical general Dirichlet zero-density estimate, uniform in conductor Q and height H, rather than the existing fixed-height Gaussian compactness argument. The relevant published estimate is

\[
\sum_{q\le Q}\sum_{\chi\bmod q}^{*}N(\sigma,H,\chi)
\ll (Q^2H)^{3(1-\sigma)/(2-\sigma)}\log^{13}(QH).
\tag{8}
\]

An independent audit opened the original Montgomery paper through its full primary-paper translation and Inoue’s precise restatement, Lemma1 on p282. Both include ordinate zero through |Im rho|<=H. The published ranges are Q>=1,H>=2 and1/2<=sigma<=1. We use sigma=6/7 strictly below7/8 and Q=2MX, covering strict real-part and modulus conventions. No relation between Q and H is imposed by this lemma; the relation in Inoue’s subsequent Proposition3 belongs only to that later proposition.

Call a prime d bad if some actual twist has a zero with Re rho>=7/8 and |Im rho|<=sqrt(d). For d>11 every primitive untwisted conductor f divides18480 and is coprime to d. Its twist has primitive conductor fd. Each bad prime supplies at least one primitive character with a counted zero. The same primitive character/conductor cannot arise from two different primes d>11: d is the unique prime factor of that conductor exceeding11. Thus the number of bad primes up to X is no greater than the total primitive zero count at Q=2*18480X and H=sqrt(X).

Apply (8) at sigma=6/7, strictly below7/8, so any strict-zero-region convention includes the actual equality-line zero. Its exponent is3/8, giving

\[
\#\{d\le X:\ d\text{ bad}\}\ll_M X^{15/16}\log^{13}X
=O_M(X^{31/32}).
\tag{9}
\]

The existing nonsummability theorem for allowed residue-class primes, together with the existing L-series summability argument for a counting exponent less than one, now shows that the good allowed primes are cofinal. If they were bounded, the residue-class prime series beyond a finite set would be supported on the bad primes and would converge, contradicting that source theorem. This uses no new PNT-in-progressions or APVK premise.

Choose one sufficiently large good allowed prime d. Put N=floor(sqrt(d)); ensure N>=max(5000,T). Its avoidance at sqrt(d) gives the caller's original finite-height avoidance at T and makes its whole twisted boundary mass a tail. From (4),

\[
A_{V,d}\le\frac{2}{L(N-1)}\{\log(24Md(N+5))+1\}
=O(\log d/\sqrt d)\longrightarrow0.
\tag{10}
\]

The same prime appears in the avoidance, the finite contribution, the tail and the eventual endpoint receiver. Combining (7) and (10), for every epsilon>0 and every finite caller height T there is one allowed prime d with

\[
\operatorname{TwistsAvoid}(d,7/8,T),\qquad A_d\le A_U+A_{V,d}<0.024+\epsilon.
\tag{11}
\]

In particular (11) gives an actual strict budget below one, or below one half with ample margin. It is an existence theorem: no numerically specified d with certified avoidance is extracted from the implicit constants in (8). It is stronger than a conditional endpoint wrapper because (7)--(10) supply the actual arithmetic budget from separate established analytic inputs, subject to authenticating those inputs and formalizing them. It is not a Lean-qualified proof yet. `SevenEighthsNonvanishing` must still be supplied to turn this budget into the existing eventual coefficient-one prime-error upper at7/8.

An explicit sufficient size threshold is available. For N=floor(sqrt d)>=10000, use d<(N+1) squared and
(N+1) squared(N+5)<=8N cubed. Therefore

\[
A_{V,d}\le H(N):=\frac{2\{\log(192MN^3)+1\}}{L(N-1)}
\le H(10000)<\frac{180224}{7769223}<\frac1{40}.
\]

The function H is decreasing for N>=5: differentiating the numerator divided by N-1 gives a numerator at most3-(log(192M)+1)<0. The exact numerical comparison uses log(192M10000 cubed)<43 and L>777/2048, so the rational bound is 2(43+1)/((777/2048)9999)=180224/7769223. The root's independent rational diagnostic certifies the logarithm upper bound using a positive exponential partial sum.

Thus any good allowed prime with d>=max(100000000,T squared) has the caller's avoidance at T and A_d<3/125+1/40=49/1000<1/20. Cofinality supplies such a prime; the size condition is not a numerical claim that a particular prime in this range is good.

For one literal finite/tail split of the actual signed residue, use the fixed cutoff5000. For the selected d above, both U and V_d vanish below5000, so its actual signed finite part is exactly zero. The remaining same-prime signed tail is bounded by E(M,5000)+E(Md,floor(sqrt d))<49/1000. The twisted contribution between5000 and floor(sqrt d) is zero by that same prime's avoidance. These distinct family cutoffs never select different primes and do not leave an intermediate height interval unpaid.

## 7. Why the old fixed-height argument cannot certify this coupling

The existing `zero_density_quadTwist` fixes a height y and obtains a positive lower bound c(y) for the Gaussian Mellin factor on a compact rectangle. Its exceptional-prime bound applies only beyond a threshold x^eta>K/c(y)^2. The Mellin factor is a gamma factor, whose large-height size decays exponentially. Consequently the certified search threshold from this particular proof has logarithm proportional to y/eta, not o(y). The theorem itself provides no explicit upper bound on the selected prime at all.

Even if a separate prime-count argument bounded a selected prime by that search cutoff, inserting the resulting log d=O(y/eta) guarantee into (5) leaves a constant-sized tail bound. At the endpoint eta<1/24, the leading gamma-based ratio and the displayed Jensen constant would leave a bound of order pi/(eta log(19/13)), greater than198. This is a failure of that quantitative route to certify a useful budget. It is not a lower bound on the actual residue mass or on the smallest good prime. The uniform-density route (8) changes the height dependence and therefore avoids this obstruction.

## 8. Scope near one half and circularity

For a height d^a, the general-conductor density route needs

\[
(2+a)\frac{3(1-\sigma)}{2-\sigma}<1.
\]

Some positive a exists only when sigma>4/5. Thus this all-character density estimate cannot reach exponents tending to1/2. More fundamentally, a finite growing-height avoidance theorem for many primes does not give a single prime avoiding zeros at every height. For any one selected d the high tail can still contain zeros.

At7/8 this is compatible with the endpoint budget because `SevenEighthsNonvanishing` separately excludes zeros strictly to the right of that boundary, and only the weighted boundary mass remains. At beta<7/8, controlling the norm mass on Re rho=beta does not neutralize a nonzero residue at a larger real part: its factor x^(Re rho-beta) eventually overwhelms every fixed amplitude. Replacing the missing location statement by global nonvanishing at beta, or deriving that statement from the desired selected-prime upper, would reinsert the desired conclusion and be circular. Neither (4), (5), nor (11) provides all-height cancellation at those lower exponents.

## 9. New files and qualification boundaries

- `SignedBoundaryTail.lean`: two public actual-source candidates, both with literal independent expected propositions frozen before their bodies.
- `LogTailCheck.lean`: isolated elementary prototype, stock Lean PASS; `LogTailBound.lean`: exact canonical promotion, requiring a fresh named-export receipt. The expectation is explicitly retrospective to the prototype and frozen before canonical promotion. Body identity is in `log_tail_promotion_identity.json`.
- `tail_numeric_certificate.json`: exact rational inequalities for cutoffs500 and5000, plus explicitly uncertified numerical tail evaluations.
- `tail_source_identities.json`: exact assigned-base blobs and SHA256 hashes for ten upstream mathematical sources.

No frozen S2 unit was promoted; no independent S2.04 supplier was claimed; no actual arithmetic dependency closure or alternate-checker receipt was obtained here.

## 10. Independent adversarial audit and matrix consequence

The new paper selection argument was reread against the root's `SIGNED_BOUNDARY_RESEARCH.md` and the underlying sources. No hidden global nonvanishing premise or moving-prime substitution was found. The following seams were checked explicitly:

1. Montgomery's original definition uses the symmetric height box, including ordinate zero. Inoue's Lemma1 has the same absolute-height convention and explicitly states the exponent3(1-sigma)/(2-sigma), log power13, Q>=1,H>=2, and the full sigma range. The restriction Q<=(log H)^(alpha/4) appears in the subsequent Proposition3 and is not a hypothesis of the density theorem used here. The original sum's strict q<Q convention is safely covered by choosing Q=2MX.
2. The actual twist of a primitive ancestor of conductor f|18480 has conductor fd for d>11. Its Legendre character has primitive conductor d; the two conductors are coprime. The source's own `zero_density_quadTwist` proof contains this conductor-product argument. Distinct large primes cannot yield the same primitive conductor because fd has a unique prime divisor greater than11.
3. Platt's counted region includes all zeros with absolute ordinate at most the cutoff, including real zeros. The conductor-one principal case remains separately treated. No full GRH premise was substituted for the finite verified range.
4. The pinned AP theorem is genuinely about non-summability of Lambda(p)/p=log(p)/p on the required invertible residue class. A bad-prime counting exponent31/32 makes the corresponding weighted series summable by a direct dyadic comparison, so bounded good primes would contradict this theorem.
5. The prime is selected once. N=floor(sqrt d) is then a cutoff for that same prime's already established avoidance box; it does not select a new prime. The tail vanishes as the selected good primes tend to infinity. After one sufficiently large prime is selected, all observation horizons use it unchanged.

There is a dimension-uniform matrix consequence. Suppose actual conjugate symmetry is available and the actual grouped boundary mass is A_d<1. For distinct frequencies lambda_i, the differences lambda_i-lambda_j in any fixed row are distinct. Hence every row of R_ij=r_d(theta+i(lambda_i-lambda_j)) has total absolute mass at most A_d. The same holds for columns. For every vector z,

\[
\Re(z^*Rz)\le A_d\sum_i|z_i|^2,
\qquad z^*(I-R)z\ge(1-A_d)\sum_i|z_i|^2.
\]

The elementary estimate2|z_i||z_j|<=|z_i| squared+|z_j| squared proves this directly. Thus the paper choice A_d<1/20 supplies a uniform spectral margin greater than19/20 for every finite distinct-frequency test. The untwisted mass bound gives a margin greater than122/125. This is stronger than merely verifying each principal minor. It also explains why the higher-dimensional restrictions do not force nonvanishing once a genuinely small full coefficient mass has been supplied. Repeated frequencies require the kernel1_{lambda_i=lambda_j} in place of the ordinary identity matrix; injectivity must not be dropped.

Primary sources independently opened in this audit:

- Montgomery original paper, primary Russian translation: https://www.mathnet.ru/eng/mat564 (first page, definition and Theorem1, equation4).
- Inoue author article: https://www.numdam.org/item/JTNB_2021__33_2_273_0.pdf (p282, Lemma1; density definition includes |Im rho|<=H).
- Platt author version: https://arxiv.org/pdf/1305.3087 (Theorems3.2 and7.1).

The stock-checked isolated helper source SHA256 is `dc6255fa2e5ecec8f296b450264f6e4c6c9dae1d26177ffc29eafafecd69b176`. Its exact declaration span was promoted with SHA256 `ff569981184a6b068ab3d0eff60d7a13ffaf91d14082c89ec6b87abaf3b14010`; canonical file identity and fresh check status remain separate from this prototype evidence.
