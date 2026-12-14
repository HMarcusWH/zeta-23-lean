# What fixed affine radical tests can recover in the moving prime sum

A broad family of terms built from the repeated prime factors of a single integer has a polynomial **signed** bound. Using even several affine radical tests to replace the von Mangoldt function and charging the error **in absolute value** loses asymptotically the entire absolute prime mass. This second statement uses actual integer primes and their exact weights. It applies even if the height inequalities in OpenAI, [*The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf) (11 December 2026), Theorems A and D, are granted. Neither proof uses those inequalities or assumes RH.

## 1. Normalization

Use integers $n\to\infty$, $p=n+\lfloor\sqrt n\rfloor$, $n\le q\le n\lceil\log_2 n\rceil$, $0\le\theta\le1$ and
$$
 t=n+\theta\exp(-(\log n)^2),\qquad X=e^t,\qquad
 \sigma=\frac{\sqrt{2p/3}}q.
$$
All estimates below are uniform in $q,\theta$ unless indicated otherwise. With $\nu_h$ uniform probability on $[-h,h]$, let
$$
 f=\nu_{1/q}^{*p}*\mathop{*}_{l\ge1}\nu_{2^{-l}/q},\qquad
 g_c=(\partial_u^2-1/4)(e^{icu}f),\qquad K=g_a*g_b
$$
for the fixed centers $a,b$ of the moving test. The proofs work for any fixed real centers. Define, for $y>0$,
$$
 V(y)=y^{-1/2}K(t-\log y),\qquad W(y)=|V(y)|,\qquad I=[e^{-3}X,e^3X].
$$
The support of $K$ lies in $[-2(p+1)/q,2(p+1)/q]\subset[-3,3]$ for large $n$. Thus $V,W$ are supported on $I$. In the physical formula of the moving test, the mixed entry is $-\sum_m\Lambda(m)V(m)+O(e^{-2n})$ with $\Lambda(\ell^k)=\log\ell$ for prime $\ell$ and $k\ge1$, zero elsewhere. All integer sums below run over positive integers.

## 2. A signed upper bound from powerful divisors

Write $d(m)=m/\operatorname{rad}(m)$, with $d(1)=1$. This number encodes the prime valuations at least two, including their exact values. For any complex functions $A,B$ bounded by $M$ on the integers up to $Y=e^3X$,
$$
 \left|\sum_m \big(A(d(m))+B(d(m))\log m\big)V(m)\right|
 \ll M q^5 n^2. \tag{1}
$$
In particular $\log\operatorname{rad}(m)=\log m-\log d(m)$ costs at most $O(q^5 n^3)$.

Indeed $\widehat K(z)=\int e^{-zu}K(u)\,du$ contains the factor $(z^2-1/4)^2$ by integration by parts. Substitution gives $\int V(y)(\log y)^j\,dy=0$ for $j=0,1$ using the double zero at $1/2$. For $k=0,1$ one has $\|K^{(k)}\|_1\ll q^{4+k}$. Each derivative of the unmodulated density can be put on a separate uniform factor whose derivative has total variation $q$. Modulation adds only bounded coefficients. Consequently
$$
 \operatorname{Var}\big(V(y)(\log y)^j\big)\ll X^{-1/2}q^5 n^j,\qquad j=0,1.
$$
Comparison on each interval of length $D$ with its right endpoint shows that a sum over multiples of $D$ differs from $1/D$ times the integral by at most this variation.

For $F(m)=A(d(m))$ put $h(D)=\sum_{k\mid D}\mu(k)F(D/k)$. If a prime divides $D$ exactly once, the pairs of squarefree $k$ differing by that prime cancel. Thus $h$ is supported on powerful integers, which have the form $u^2v^3$ with $v$ squarefree. Since $|h(D)|\le M2^{\omega(D)}$ for $D\le Y$,
$$
 \sum_{D\le Y}|h(D)|
 \le M\sum_{v\le Y^{1/3}}\tau(v)\sum_{u\le \sqrt Y/v^{3/2}}\tau(u)
 \ll M\sqrt Y\log(2Y).
$$
Here $\tau$ counts divisors and $\sum_v\tau(v)v^{-3/2}<\infty$. Expand $F(m)=\sum_{D\mid m}h(D)$ and repeat for $B$. The variation bounds give (1).

## 3. A sharp obstruction for absolute errors

Fix finitely many pairwise nonproportional primitive integral affine forms $L_i(m)=a_i m+b_i$, $a_i>0$, including the form $m$. Let $S$ be a fixed finite set of primes containing all prime divisors of the $a_i$ and of the nonzero determinants $a_i b_j-a_j b_i$ for $i\ne j$. Fixed constant factors can also be included by putting their primes in $S$. On the interval $I$ all forms are positive for large $n$. Use the pattern
$$
 \mathcal R(m)=\big(d(L_i(m)),\ (v_\ell(L_i(m)))_{\ell\in S}\big)_i.
$$
Suppose $P=P_{n,q,\theta}$ is any complex predictor such that on the ordered integers in $I$ of **each fixed pattern** the sequence $\Re P(m)$ can be partitioned into $o(X\sigma/\log X)$ consecutive monotone runs. The little-oh may depend on the pattern, and is assumed uniform in $q,\theta$ for a uniform conclusion. There is no bound on the size of $P$. With $\varphi(v)=e^{-v^2/2}/\sqrt{2\pi}$ and $c_4=\int_{\mathbb R}|\varphi^{(4)}(v)|\,dv>0$,
$$
 \begin{aligned}
 \sum_m W(m)\Lambda(m)&=(c_4+o(1))\sqrt X\,\sigma^{-4},\\
 \sum_m W(m)|\Lambda(m)-P(m)|&\ge(c_4-o(1))\sqrt X\,\sigma^{-4}. \tag{2}
 \end{aligned}
$$
The zero predictor attains this asymptotic minimum. The order of the run threshold is sharp. A predictor that retains $\Lambda$ just at primes in $|\log(m/X)|\le R\sigma$ and vanishes elsewhere uses $O_R(X\sigma/\log X)$ runs and saves a positive fraction of the absolute mass for any fixed $R>0$.

For example, consider the radical/height data from a fixed list of triples such as $(1,m,m+1)$, $(h,m-h,m)$ for fixed $h$ on its coprime domain, and $(m,m+1,2m+1)$. On a fixed pattern the logarithm of the radical of a product of distinct listed forms equals the sum of their logarithms minus a pattern-dependent constant. Every prime shared by two forms divides their determinant. Thus common factors, coprimality branches and repeated valuations are all accounted for. A linear combination of these log radicals, log heights of affine forms and constants has derivative with a polynomial numerator of bounded degree after clearing denominators. Unless constant it has only boundedly many monotonicity intervals. The same run bound holds for any fixed list of comparisons between such expressions, with piecewise selection, maxima, minima and clipping. Coefficients and thresholds may depend on the parameters and pattern. Dyadic ranges of logarithmic affine heights add only boundedly many cuts on $I$.

This covers a direct use of fixed affine radical inequalities as pointwise substitutes in a triangle inequality. Arbitrary decoding of an integer from its radical value, growing lists of auxiliary forms, and global signed estimates are outside this conclusion. In particular (2) gives no lower bound for the absolute value of the **signed sum** of errors.

## 4. Absolute mass and local regularity

The rescaled kernel $F_n(v)=\sigma^5K(\sigma v)$ tends to $\varphi^{(4)}(v)$ uniformly and in $L^1$, and $\sup_v|F_n'(v)|\ll1$. For the Fourier convention $e^{-i\xi v}$ its transform is
$$
 (\xi^2+\sigma^2/4)^2
 \prod_{c\in\{a,b\}} \left[
 \operatorname{sinc}\left(\frac{\xi-c\sigma}{q\sigma}\right)^p
 \prod_{l\ge1}\operatorname{sinc}\left(\frac{2^{-l}(\xi-c\sigma)}{q\sigma}\right)
 \right],
$$
where the two factors are counted with multiplicity and $\operatorname{sinc}(x)=\sin(x)/x$ with its removable value. Since $q\sigma=\sqrt{2p/3}$, Taylor expansion gives the pointwise limit $\xi^4 e^{-\xi^2/2}$.

For detail on domination, split each block of $p$ equal factors into three groups of at least $p/4$ factors for large $p$. Each undifferentiated group with argument $u=(\xi-c\sigma)/(q\sigma)$ is $O_N((1+|\xi|)^{-N})$ for every fixed $N$ and sufficiently large $p$. Use $|\operatorname{sinc}(u)|\le e^{-c_0u^2}$ for $|u|\le1$ with $c_0>0$, a strict constant bound below one on $1\le |u|\le2$, and $|u|^{-1}$ for $|u|\ge2$. Each group has first and second derivatives bounded uniformly because the normalized sum of its independent uniforms has bounded second moment. The dyadic block has bounded moments by its support. Two differentiations leave a full equal-factor group untouched, so the transform and its first two derivatives have uniform integrable decay, also after multiplication by $\xi$. Fourier inversion and two integrations by parts give the asserted uniform convergence and derivative bound, and $|F_n(v)|\ll(1+v^2)^{-1}$ gives $L^1$ convergence.

In particular $\|W\|_\infty\ll X^{-1/2}\sigma^{-5}$ and $W$ is Lipschitz with constant $O(X^{-3/2}\sigma^{-6})$. The classical prime number theorem with error $\psi(y)-y=O_A(y/\log^A y)$ for any fixed $A$ (for example [Johnston and Yang, explicit bounds](https://arxiv.org/abs/2204.01980)) and partial summation give
$$
 \sum_m\Lambda(m)W(m)
 =\int W(y)\,dy+o(\sqrt X\sigma^{-4})
 =\sqrt X\,\sigma^{-4}\int e^{-\sigma v/2}|F_n(v)|\,dv+o(\sqrt X\sigma^{-4}).
$$
Indeed the variation of $W$ is bounded by that of $V$ in §2 and $A$ can be taken arbitrarily large. On the support $|\sigma v|\le3$. The same argument restricted to $|\log(y/X)|\le R\sigma$ costs at most two additional jumps bounded by $\|W\|_\infty$ in the variation. The resulting limit constant is $c_4(R)=\int_{-R}^R|\varphi^{(4)}(v)|\,dv$. Prime powers of exponent at least two contribute $O(n^2\sigma^{-5})$ by counting at most $O(\sqrt X\log X)$ such powers. This proves the first assertion of (2). The same prime number theorem applied at the two endpoints gives $O_R(X\sigma/\log X)$ primes in the restricted interval, proving the sharpness assertion.

## 5. A short upper sieve

Fix $R>0$, write $J=[Xe^{-R\sigma},Xe^{R\sigma}]$ and $H=|J|\sim2RX\sigma$. For any $M\le X^{1/2}$ and any reduced class $a\bmod M$,
$$
 \#\{s\in J:\ s\text{ prime},\ s\equiv a\bmod M\}\ll \frac H{\phi(M)\log X}. \tag{3}
$$
Here $\phi$ denotes Euler's totient. For a direct proof take $z=X^{1/20}$ and squarefree indices $d\le z$ coprime to $M$. For real weights with $\lambda_1=1$ the squared divisor sum $(\sum_{d\mid m}\lambda_d)^2$ majorizes the prime indicator in $J$. Summing in the progression gives
$$
 \frac HM\sum_{d,e}\frac{\lambda_d\lambda_e}{[d,e]}
 +O\left(\left(\sum_d|\lambda_d|\right)^2\right).
$$
The quadratic sum equals $\sum_r\phi(r)y_r^2$ with $y_r=\sum_{r\mid d}\lambda_d/d$, by $\gcd(d,e)=\sum_{r\mid d,e}\phi(r)$. Choose $y_r=\mu(r)/(\phi(r)G)$ on the same squarefree indices, $G=\sum_r1/\phi(r)$. Inversion gives $\lambda_d=d\sum_{d\mid r}\mu(r/d)y_r$, hence $\lambda_1=1$ and $|\lambda_d|\le d/\phi(d)\le z$. The quadratic sum is $1/G$. Grouping by radicals gives $G\ge\sum_{m\le z,(m,M)=1}1/m$, since $\sum_{\operatorname{rad}(m)=r}1/m=1/\phi(r)$ for squarefree $r$. Factoring off all prime factors of $M$ in the harmonic sum up to $z$ shows the restricted sum is at least $(\phi(M)/M)\log z$. The error $O(z^4)$ is absorbed uniformly. This proves (3).

## 6. Matching primes to composites

Fix $\epsilon>0$. Choose a large fixed $B$ exceeding all primes in $S$. Then choose a fixed integer $h\ge2$ sufficiently large and put $D=\prod_{\ell\le B}\ell^h$ over primes. Outside at most $O(\epsilon H/\log X)+o(H/\log X)$ primes $s\in J$, all three integers $s-D,s,s+D$ have the same pattern from a finite list depending only on $B,h$ and the forms.

To see this, exclude $s$ for which $\ell^h\mid L_i(s)$ for some prime $\ell\le B$. A prime dividing the leading coefficient cannot divide the form by primitivity. Otherwise one progression is involved. A nonunit class contains no prime in $J$ for these moduli. By (3) the cost divided by $H/\log X$ is bounded by a constant times $\sum_{\ell\le B}1/\phi(\ell^h)$, arbitrarily small for large $h$. The remaining small-prime valuations agree at all three points. For primes $\ell>B$ exclude $\ell^2\mid L_i(s+jD)$ for $j=-1,0,1$. Up to $X^{1/4}$, (3) bounds the relative cost by $O(\sum_{\ell>B}1/\phi(\ell^2))=O(1/B)$ independently of $D$. Above $X^{1/4}$, counting all integers in each progression costs $O(HX^{-1/4}+\sqrt X)$ since the forms at the three points are $O(X)$ for large $X$. This proves the claim. In particular the form $m$ ensures that both neighbors of a surviving prime are squarefree.

Discard also primes with another prime at a nonzero distance at most $2D$. For any one fixed signed gap $k$ in this range, take a fixed squarefree modulus $Q$ made from primes $\ell>2D+1$. The conditions that $s,s+k$ are prime leave at most $\prod_{\ell\mid Q}(\ell-2)$ classes. Applying (3), the limiting upper proportion relative to $H/\log X$ is at most an absolute constant times $\prod_{\ell\mid Q}(\ell-2)/(\ell-1)$. This can be made arbitrarily small since the reciprocal prime sum diverges. There are finitely many gaps for the chosen $D$. Thus the additional discard is $o(H/\log X)$, the remaining triples are disjoint, and the two neighbors are composite with $\Lambda=0$.

Each triple lies in $I$ for large $n$. Among the finitely many retained patterns, only $o(H/\log X)$ disjoint triples can straddle a break of the ordered monotone runs. In every remaining triple some neighbor $m$ has $\Re P(m)\ge\Re P(s)$. Therefore
$$
 |\Lambda(s)-P(s)|+|\Lambda(m)-P(m)|\ge\log s.
$$
After weighting, the contribution is at least $\min(W(s),W(m))\log s$. The Lipschitz bound shows that replacing this minimum by $W(s)$ costs at most $O(D X^{-3/2}\sigma^{-6}\log X)$ per pair, negligible in total. The discarded prime mass is $O_R(\epsilon\sqrt X\,\sigma^{-4})+o(\sqrt X\,\sigma^{-4})$ by the supremum bound. Sum over disjoint pairs, let $\epsilon$ decrease to zero, then let $R$ tend to infinity. This proves (2).

The exponential scale lost in (2) is $\sqrt X\,\sigma^{-4}=e^{n/2+o(n)}$. The moving test needs a subexponential upper for the signed prime expression. Bound (1) controls the specified radical terms independently, while (2) identifies the cancellation still required if those terms or fixed affine variants are used as replacements.
