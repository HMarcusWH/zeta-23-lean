# A fixed interval of translations and a real interpolation formula

**Result.** One untranslated sine probe and a two-unit interval of translates suffice for the signed test. There is also a single positive quadratic expression in the contour data with the same detection rate. The entire contour, including the original derivative tests, can be supplied from $O(L/\log L)$ real zeta samples with $O(L)$ bits of input accuracy. The proof uses no growing verification height. It does not bound the signed expression at arbitrarily large lengths.

The [finite replay](interpolate.py) uses 256 real samples to reproduce all ten intervals of the earlier length-100 contour calculation. It reduces the number of zeta evaluations and still evaluates polynomials at all 1,275 nonnegative-frequency nodes. There is no claim of a speedup or a better bit complexity.

## 1. One probe, no derivative orders to choose

Let $L\to\infty$, $K=\lfloor L/\log L\rfloor$ and let
$$
 f=(D^2-1/4)\sin^{2K}(\pi t/L)
$$
on $[0,L]$, extended by zero. Write $s=1/2+w$ and
$$
 F(w)=\frac{s-1}{s}\zeta(s),\qquad C(w)=-F'(w)/F(w).
$$
Use $C$ also for the causal convolution, initially defined on a right Laplace line. Write $\Delta=\sup_{\rho}(\Re\rho-1/2)$ over nontrivial zeta zeros, and define the real signed profile
$$
 Z_L(x)=\int_0^{L-x} f(t+x)(Cf)(t)\,dt,\qquad 0\le x\le2 .
$$
Thus the overlap lengths range from $L-2$ to $L$ with the probe held fixed. This is the earlier measured scalar at $x=0$. It is not a family of independently rescaled sine powers.

**Theorem 1.** For either choice of sign and every real $r\ge1$,
$$
 \boxed{\quad\lim_{L\to\infty}\frac1{rL}
 \log\left(1+\int_0^2 [\pm Z_L(x)]_+^r\,dx\right)=\Delta .\quad}     \tag{1}
$$
Under RH the profile is uniformly $O(L^2)$. In particular a subexponential upper for just the positive mass in (1), at arbitrarily large $L$, would suffice. The same holds for the sum of both square masses. Section 2 gives the latter as a single finite positive quadratic form up to negligible error in its square root.

### Proof

Use [Native §1](https://github.com/HMarcusWH/zeta-23-lean/blob/6a447779cdcfbeb2d7513f2f4e2993065aeb4244/research/step4-local-20261212/dual/operator/Native.md). For distinct centered sites $p=\rho-1/2=\delta+i\gamma$ with $\delta>0$ and multiplicity $m_p$, put
$$
 M=(2K)!(\pi/L)^{2K},\quad
 A(w)=\frac{M(w^2-1/4)}{w\prod_{\ell=1}^K(w^2+(2\pi\ell/L)^2)},\qquad
 \Psi(w)=\widehat f(w)=(1-e^{-wL})A(w).
$$
The causal operator equals a stable part $C_0$ minus the terms $m_p e^{pt}\Psi(p)$ on this input. The bound $\|C_0f\|_2=O(L^{3/2})$ and $\|f\|_2=O(\sqrt L)$ handle the stable part uniformly. In the growing terms one may extend the lower endpoint in $t$ to $-x$ with bounded error, because $\|f\|_\infty=O(1)$, $|e^{pt}|\le1$ there and $\sum m_p|\Psi(p)|=O(1)$. The last bound follows from (2) below and $\sum m_p/|p|^2<\infty$. Since $\Psi(-p)=e^{pL}\Psi(p)$, this gives
$$
 Z_L(x)=-\sum_{\delta>0} m_p e^{p(L-x)}\Psi(p)^2+O(L^2).
$$
For $\Omega=2\pi K/L$ the product formula gives, uniformly at these sites,
$$
 |\Psi(p)|\le 4 M |p|^{1-2K}(1-\Omega^2/|p|^2)^{-K},\qquad
 \log|\Psi(p)|=-2K\log\log L+O_p(K)\quad(p\text{ fixed}).        \tag{2}
$$
Use $|\gamma|>4$ as in Native, and Stirling for the fixed-site estimate. This proves the upper rates and the RH assertion.

Suppose first $\Delta>0$ is attained and choose $p_*=\Delta+i\omega$ of smallest positive ordinate at that displacement. Its pair dominates uniformly in $x$ in units of $e^{\Delta L}|\Psi(p_*)|^2$. To check this, choose a fixed $R>|p_*|$. In the finite set $|p|<R$ smaller displacements lose exponentially in $L$, and larger moduli at the same displacement lose exponentially in $K$. For the tail use the lower bound $|\Psi(p_*)|\gg_* M|p_*|^{1-2K}(1+\Omega^2/|p_*|^2)^{-K}$ and factor out $\sum m_p/|p|^2$. The remaining ratio costs $O_{R,*}((|p_*|/R)^{4K}e^{O_*(K\Omega^2)})=o(1)$. Thus the leading profile after this scaling is
$$
 -2m_{p_*}e^{-\Delta x}\cos(\omega x+\phi_L)+o(1).
$$
The interval contains a whole period since $\omega>4$. Either sign has a fixed positive mass uniformly in the initial phase. This proves the lower limit in the attained case.

If the supremum is unattained, for $0<c<\Delta$ use the distinct sites $\mathcal Z_c$ with $\delta>c$ and $\gamma>0$. By [Ingham's estimate](https://arxiv.org/pdf/2507.15184#page=1) their count through height $Y$ is $O_c(Y^{3(1/2-c)/(3/2-c)}\log^5(2Y))$. The exponent is less than one. Therefore
$$
 D_c=\sum_{\mathcal Z_c}\pi/\gamma<\infty,\qquad D_c\to0\quad(c\uparrow\Delta)
$$
by dominated convergence. Fix $c$ as close as desired to $\Delta$ with $3D_c<2$. Take $p_*=\delta_*+i\omega$ of least positive ordinate in $\mathcal Z_c$. For each other site there convolve the probability on $0,d_p=\pi/\gamma$ with masses proportional to $e^{-\delta d_p},1$. These shifts annihilate $e^{-px}$ and its conjugate. Their sum lies in $[0,D_c]$, so the infinite convolution $\nu$ exists. At $p_*$ every multiplier is nonzero, since vanishing would require $\delta=\delta_*$ and $\omega/\gamma$ an odd integer, forcing the identical site. The deviations from one are summable by $D_c<\infty$. The product at the target is therefore nonzero.

The resulting average $\int Z_L(x+u)d\nu(u)$ on $0\le x\le2-D_c$ is a cosine with exponential envelope of size $e^{\delta_* L-o(L)}$ plus an error $O(e^{cL}+L^2)$. The whole period $2\pi/\omega\le2D_c$ fits. For either sign, convexity gives
$$
 \int_0^{2-D_c}\left[\pm\int Z_L(x+u)d\nu(u)\right]_+^r dx
 \le\int_0^2[\pm Z_L(x)]_+^r\,dx .
$$
The left side has lower exponential rate $r\delta_*$. Send $c\uparrow\Delta$ after taking the lower limit in $L$. This proves (1).

## 2. A positive quadratic expression

Use the [signed contour](https://github.com/HMarcusWH/zeta-23-lean/blob/6a447779cdcfbeb2d7513f2f4e2993065aeb4244/research/step4-local-20261212/dual/contour/Contour.md) with
$$
 b=\lceil\log L\rceil,\quad T=4bL,\quad
 w_k=\sigma+2\pi i k/T,\quad \sigma=1/2+1/b,\quad
 R=12L^{1/8}/\log L,\quad N=\lceil RT/(2\pi)\rceil .
$$
Define
$$
 c_k=T^{-1} C(w_k)\Psi(w_k)\Psi(-w_k),\qquad
 S(x)=\sum_{|k|\le N} c_k e^{-w_k x}.
$$
Then $\sup_{0\le x\le2}|S(x)-Z_L(x)|=o(1)$. Indeed the bilateral correlation $D(y)=\int f(t)(Cf)(t+y)\,dt$ in that contour argument has $D(-x)=Z_L(x)$. Periodize $e^{-\sigma y}D(y)$ and evaluate at $-x$. Negative copies still vanish by support. With $\sigma_0=1/2+1/(2b)$ the positive copies have the same bound as at zero times $e^{(\sigma_0-\sigma)x}\le1$. The frequency tail also costs no more since $|e^{-w_k x}|\le1$. This uses the order-zero case of the absolute error estimate (2) in the cited contour proof.

The number
$$
 \mathcal A_L=\sum_{|k|,|\ell|\le N}c_k\bar c_\ell
   \frac{1-e^{-2(w_k+\bar w_\ell)}}{w_k+\bar w_\ell}
     =\int_0^2 |S(x)|^2\,dx\ge0                                  \tag{3}
$$
uses one fixed positive definite Toeplitz matrix at each $L$, because distinct exponentials are linearly independent on the interval and $w_k+\bar w_\ell$ depends only on $k-\ell$. The double sum may be grouped by that difference. By the reverse triangle inequality on $L^2$, its square root differs from $\|Z_L\|_{L^2(0,2)}$ by $o(1)$. Consequently
$$
 \lim_{L\to\infty}\frac{\log(1+\mathcal A_L)}{2L}=\Delta .
$$
The conclusion still holds for the interpolation below. Under RH $\mathcal A_L=O(L^4)$, so $\mathcal A_{n^2}\le(n^2)^5$ on any unbounded sequence of positive integers $n$ is equivalent to RH. Positivity supplies the opposite inequality. Neither it nor a bound for one summand gives the missing upper.

## 3. Recovering the whole contour from real values

Write
$$
 H(w)=(s-1)\zeta(s),\qquad C(w)=\frac1s-\frac{H'(w)}{H(w)},\qquad s=1/2+w.
$$
The simple pole is removed and $H$ is entire. The following construction shares its real input across all the $O(L^{9/8})$ nonnegative contour nodes and across all $0\le j<\lceil\sqrt L\rceil$ in the earlier signed sums. It requires no numerical derivatives of zeta.

**Theorem 2.** Either of the following real data sets suffices. Each sample needs absolute accuracy $2^{-L}$.

* With the functional equation, take $m=\lceil L/(3\log L)\rceil$ equally spaced samples of $\zeta(1/2+x)$ for $1\le x\le3/2$, including the endpoints. Use also the real factors in (4) below to the same accuracy.
* Without evaluating gamma factors, take $m=\lceil2L/(3\log L)\rceil$ equally spaced samples for $3/2\le x\le5/2$, including the endpoints.

Interpolate $H$ at the corresponding real nodes, including reflected nodes in the first case, by the unique polynomial $P$ of degree less than the number of nodes. Use $\widetilde C=1/s-P'/P$ in place of $C$ at the contour. For all sufficiently large $L$ these denominators are nonzero. The errors in the finite $S(x)$ for $0\le x\le2$, and simultaneously in every original derivative sum at zero, are at most $\exp((-1/12+o(1))L)$. This is an input-count and accuracy statement. It does not bound the running time of the polynomial evaluation.

### Interpolation estimate

For the first option, [zeta reflection](https://dlmf.nist.gov/25.4) in the form $\xi(s)=\xi(1-s)$ gives
$$
 H(-x)=\pi^{-x}\frac{\Gamma(5/4+x/2)}{\Gamma(5/4-x/2)} H(x).       \tag{4}
$$
This follows by writing $\xi(s)=\pi^{-s/2}\Gamma(1+s/2)H(w)$. All real factors are bounded on the stated interval, so the input errors for $H$ are $O(2^{-L})$.

An explicit growth bound for integer $B\ge3$ is
$$
 \max_{|w|=B}|H(w)|\le M_B=8(B+2)^3(2+B!)5^B.                    \tag{5}
$$
For $\Re s\ge1/4$ use the fractional-part integral
$H(w)=s-s(s-1)\int_1^\infty \{y\}y^{-s-1}dy$.
Its modulus is at most $(B+1)+4(B+1)^2$. Otherwise use
$\zeta(s)=2^s\pi^{s-1}\sin(\pi s/2)\Gamma(1-s)\zeta(1-s)$.
Apply the first bound at $1-s$, use $|\sin(\pi s/2)/s|\le(\pi/2)e^{\pi B/2}$ by integration, and bound $|\Gamma(1-s)|\le 2+B!$ by splitting the gamma integral at one. Here $3/4<\Re(1-s)\le B+1/2$ and $e^{\pi/2}<5$. These bounds give (5).

Let $D$ denote the number of nodes, counting reflections. For a disk $|w|\le r$ with $3<r<B$, the interpolation remainder using exact values is bounded by
$$
 \frac{B M_B}{B-r}\left(\frac{r+5/2}{B-5/2}\right)^D .             \tag{6}
$$
Indeed in the Cauchy interpolation formula the numerator contains one factor $w-x$ per node and the denominator contains the corresponding factor at the integration point on $|w|=B$. Use $r=R+4$ and $B=\lceil L/(\log L)^2\rceil$. Then $\log M_B=o(L)$, $\log(r+5/2)=(1/8+o(1))\log L$, and $\log(B-5/2)=(1+o(1))\log L$. Both choices have $D=(2/3+o(1))L/\log L$, so the bound is $\exp((-7/12+o(1))L)$.

In both options the ordered real nodes are separated by at least $c/D$ for an absolute $c>0$. The denominator of the $j$th Lagrange basis polynomial, indexed from zero, has modulus at least $(c/D)^{D-1}j!(D-1-j)!$. Thus the sum of absolute values of the basis on $|w|\le r$ is at most
$$
 \frac{(2D(r+5/2)/c)^{D-1}}{(D-1)!}
       =\exp((1/12+o(1))L).
$$
The perturbation from the real samples is therefore smaller than (6) on the exponential scale since $\log 2>2/3$. The Cauchy derivative bound on unit circles gives the same total error for $H'$ at every contour node.

On $\Re s=1+1/b$ absolute convergence of the reciprocal Dirichlet series yields $|H(w)|\ge1/(b(1+b))$. The series for zeta and its derivative give $|H'|=O((1+r)(1+b)^2)$ by integral comparison. It follows that replacing $C$ by $\widetilde C$ costs at most $\exp((-7/12+o(1))L)$ per node. The same data are used for every derivative order. Indeed $w^j\Psi(w)$ is the transform of $D^jf$, whose sup norm is $O(1)$ uniformly in these orders by the absolute Fourier coefficient sum and $\Omega<1$ eventually. Thus
$$
 |(-w_k^2)^j\Psi(w_k)\Psi(-w_k)|\ll L^2e^{\sigma L}.
$$
Together with $N/T=O(1+R)$ this proves the claimed error. In (3) the error control applies to the square root, which suffices for the rate.

## 4. A finite real-input comparison

Run **python -IB interpolate.py /path/to/dual/contour** with the [signed contour directory](https://github.com/HMarcusWH/zeta-23-lean/tree/6a447779cdcfbeb2d7513f2f4e2993065aeb4244/research/step4-local-20261212/dual/contour). The program checks the source digest and substitutes its real interpolation generator in memory in a fresh import of the contour driver. The file on disk is unchanged.

At $L=100$, take $D=256$ without reflection, $r=6$, $B=48$, and compute the real inputs on a $10^{-550}$ grid. These are conservative finite parameters chosen independently of the eventual counts. The Euler transform for $\eta(s)$ at $2\le s\le3$ uses $N_0=2200$ terms. Its error is at most $2^{-N_0}$ by integrating the geometric remainder against $t^{s-1}e^{-t}/\Gamma(s)$ as in [Strict §5](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/jet/Strict.md). The $n$th term advances in the node index by $n^{-1/255}$, computed with the existing logarithm and exponential disks. The stored center of this multiplier has modulus at most one. Since the true term also has modulus at most one, the error per step in grid units is at most the multiplier radius plus one. Sum those errors and the initial floor errors. Then divide by $1-2^{1-s}$ and multiply by $s-1$ with disks.

The integer polynomial uses factors $2d w-(3d+2j)$ for $d=255$ and $0\le j\le d$. Its common Lagrange denominator is $2^d d!$ before the fixed-point scale. For these nodes take $c/D=1/d$ in the denominator bound. The sum of (6) and the input radius times the basis bound is below $10^{-85}$ by rational arithmetic. The program checks the full unit-circle margin for each node. It evaluates the polynomial and its derivative in the variable $w/6$ by disk arithmetic at the contour driver's precision.

The resulting record equals the entire earlier $L=100$ record, with 1,275 nonnegative-frequency nodes and ten outward enclosures in units of $10^{-25}$. For example, the order-zero enclosure is
$$
 [0.7350505339334435244278885,\ 0.7350505339334435244278886].
$$
The check compares each recorded endpoint and the tail and alias allowances. This finite program tests the unreflected interpolation and the original signed sums. It does not run the reflected option or evaluate the translated integral in (3).

## 5. Removing the complex quadrature for the physical Weil tests

For the **physical** energies there is a further reduction. It trades polynomial evaluation at many nodes for polynomial root isolation. It gives no claim that finding the roots is faster.

Set $X(w)=\xi(1/2+w)$, an even entire function. Take the first set of $m$ positive nodes from Theorem 2, using real samples of $X$ to absolute accuracy $2^{-L}$. These can also be formed from the positive real zeta samples and bounded real gamma factors, with a constant multiple of that error. Use the same approximate value at a node and its reflection. Let $P_X$ be their interpolating polynomial of degree less than $2m$. It is real and even. Count the roots of $P_X$ with their multiplicities. Keep only the roots $\lambda$ with $|\lambda|\le R_*$, where **any** $R_*\in[R,2R]$ is allowed with $R=12L^{1/8}/\log L$.

Let $\tau_x f(t)=f(t-x)$, $\Psi_j(w)=w^j\Psi(w)$, and define
$$
 \begin{split}
 U_j(x)&=W(D^j f,\tau_x D^j f),\\
 V_j(x)&=\sum_{|\lambda|\le R_*}
          e^{\lambda x}\Psi_j(\lambda)\Psi_j(-\lambda).
 \end{split}                                                     \tag{7}
$$
In the second line use the roots of the polynomial only. The test vectors occupy $[0,L+x]$. In particular $U_j(0)=u_j$ in the derivative-order test. The product uses entire transforms, including the removable values in the rational expression (2).

**Theorem 3.** Uniformly for $0\le j<\lceil\sqrt L\rceil$ and $0\le x\le3$,
$$
 \#\{\lambda:|\lambda|\le R_*\}=O(L^{1/8}),\qquad
 |U_j(x)-V_j(x)|=O(e^{-cK})                                      \tag{8}
$$
for some absolute $c>0$. No zero list of zeta is needed as input. For rational real input intervals one can choose rational midpoints, form an exact rational polynomial and use any rational separating radius in the indicated range. Only finitely many radii are excluded. This does not require resolving an equality between two very close zeta ordinates.

### Proof of (8)

By the [positive theta representation](https://github.com/HMarcusWH/zeta-23-lean/blob/6a447779cdcfbeb2d7513f2f4e2993065aeb4244/research/step4-local-20261212/local/proofs/Theta.md) and Stirling's bound at positive real arguments,
$$
 \max_{|w|\le B}|X(w)|\le X(B)\le\exp(O(B\log(2B)))\quad(B\ge3).
$$
Use (6) with this bound instead of $M_B$ and with $r=4R+8$. Its proof and the sample error estimate are unchanged. Uniformly through $|w|\le 3R+1$,
$$
 |P_X-X|+|P_X'-X'|\le\exp((-7/12+o(1))L).                       \tag{9}
$$
The polynomial has $|P_X(0)|$ bounded below since $X(0)>0$. Jensen's inequality on the circles of radii $2R,3R$ now gives $O(R\log R)=O(L^{1/8})$ roots through $2R$.

For $|w|\le 3R$ at distance at least $L^{-2}$ from all true sites,
$$
 |X(w)|\ge\exp(-O(R\log(2R)\log L))=\exp(-o(L)).                 \tag{10}
$$
Use the paired Hadamard product $X(w)/X(0)=\prod_{\{p,-p\}}(1-w^2/p^2)^{m_p}$. Through $|p|\le6R$ every factor has modulus at least $L^{-4}/(6R)^2$. Above that radius sum the log loss $O(R^2/|p|^2)$ with multiplicity, at total cost $O(R\log(2R))$ by dyadic summation. These estimates use only the ordinary zero count. On the same region (9), (10) and the upper bound for $X'$ from Cauchy's estimate imply
$$
 |P_X'/P_X-X'/X|\le\exp((-7/12+o(1))L).                          \tag{11}
$$

Take the union of disks centered at all distinct true sites of modulus at most $3R$ with a common radius between $L^{-2}$ and $2L^{-2}$, avoiding the finitely many degenerate boundary intersections. Use the components meeting $|w|\le2R$. Their total boundary length and each diameter are $O(L^{-2}R\log(2R))=o(1)$. Their boundaries satisfy (10), and no root of $P_X$ through $2R$ lies outside the union by (9)–(10). Every point in these components has $|\Re w|\le1/2+2L^{-2}$. The integrand factor
$$
 e^{wx}\Psi_j(w)\Psi_j(-w)
$$
has modulus at most $\exp(L/2+o(L))$ there by the physical sup norm bound in §3. Apply the residue theorem to that entire factor times (11), using the oriented boundaries with holes if necessary. The two sums over **complete** selected components differ by at most $\exp((-1/12+o(1))L)$. This comparison does not match individual zeros across a cluster.

To pass to the desired cutoffs, every omitted true site has modulus above $2R$ and every extra polynomial root in the selected components has modulus at least $R$. For either family the inverse-square sum over these tails is bounded, using the ordinary count for the true sites and the polynomial count through $3R$ for the others. For the latter one can use Jensen at $3R,4R$ by the same interpolation bound. Put $J=\lceil\sqrt L\rceil$. From the product in §1 and
$|(1-e^{-wL})(1-e^{wL})|\le4e^{L|\Re w|}$
the combined tail costs at most a constant times
$$
 e^{L/2} M^2 R^{4+2J-4K}(1-\Omega^2/R^2)^{-2K}.
$$
Its log is at most $(4\log(2\pi/(12e))+o(1))K$, since $J\log R=o(K)$. This proves (8).

## 6. One positive statistic with only the retained polynomial roots

For $V=V_0$ in (7) set $a_\lambda=\Psi(\lambda)\Psi(-\lambda)$ and use the same list with repetitions. Put
$$
 \mathcal B_L=\sum_{\lambda,\mu} a_\lambda\overline{a_\mu}
                  E(\lambda+\bar\mu),\qquad
 E(z)=\begin{cases}(e^{3z}-e^z)/z&z\ne0,\\2&z=0.\end{cases}
$$
Then $\mathcal B_L=\int_1^3|V(x)|^2\,dx\ge0$. This expression uses $O(L^{1/4})$ summands after root selection. The interpolation polynomial itself still has order $L/\log L$ coefficients.

**Theorem 4.** For either sign and every fixed $r\ge1$,
$$
 \lim_{L\to\infty}\frac1{rL}\log\left(1+\int_1^3[\pm V(x)]_+^r dx\right)
 =\lim_{L\to\infty}\frac{\log(1+\mathcal B_L)}{2L}=\Delta.          \tag{12}
$$
Under RH $\mathcal B_L\to0$. Consequently a single inequality $\mathcal B_{n^2}\le1$ at arbitrarily large positive integers $n$ would suffice, with no derivative orders, rank statistic or choice of phases. The value is evaluated using the stated approximate real data and the polynomial, without assuming any verification height.

### Proof

By (8) it is enough to prove the assertions for $U_0$. Under RH the transform estimate in (2) for the line sites and the inverse-square sum give $U_0=o(1)$ uniformly, since $M^2=\exp(-4K\log\log L+O(K))$. In general the explicit formula, grouped in pairs $p,-p$, yields
$$
 U_0(x)=\sum_{\Re p>0} m_p e^{pL}A(p)^2(e^{px}+e^{-px})+O(1).
$$
Both conjugates are included. The error covers the line sites and the terms with $e^{-pL}-2$, which are uniformly bounded by (2) using the displayed product for $A$. The upper rates follow directly.

If $\Delta>0$ is attained, use the same dominating pair as in §1 and the same tail estimate. After dividing by its positive amplitude the leading real expression is, up to a fixed positive factor,
$$
 \cos\phi_L\,\cosh(\Delta x)\cos(\omega x)
   -\sin\phi_L\,\sinh(\Delta x)\sin(\omega x).                  \tag{13}
$$
On any fixed subinterval of $[1,3]$ containing a full period, either the cosine extrema or the sine extrema give both signs with a uniform positive margin, since $\max(|\cos\phi_L|,|\sin\phi_L|)\ge 1/\sqrt2$. Uniform derivative bounds for the fixed pair give a fixed positive mass for each sign. Using an interval away from zero keeps the hyperbolic sine away from zero.

If the supremum is unattained use the probability $\nu$ of §1 and convolve it with its reflection. The resulting even probability has support in $[-D_c,D_c]$ and annihilates both exponentials for each competitor. Its multipliers at $\pm p_*$ are identical and nonzero. Indeed the factor at the reflected argument could vanish only if $\delta_*=-\delta$, which is impossible for these sites. The product argument still applies. Take $c$ close enough that $4D_c<2$. The remaining interval $[1+D_c,3-D_c]$ contains a full period of the selected pair. The averaged leading term is of form (13) with $\delta_*$ in place of $\Delta$ and with another phase, at amplitude $e^{\delta_* L-o(L)}$. All remaining sites cost $O(e^{cL})$. Apply Jensen as in §1 and take $c\uparrow\Delta$. This proves (12).

The estimate still needed is an upper for the actual positive scalar or one of its one-sided versions. Real samples and finite root recovery control the approximation. Positivity of the quadratic expression by itself supplies no such upper. Sections 5 and 6 are analytic results and were not part of the finite replay.

## 7. A lower input count when only the cofinal criterion is needed

Keep the **same** aperture $L$, root cutoff $R_*$, sine order $K$, and formula for $\mathcal B_L$ in §6. The following smaller interpolation is sufficient for (12). It does not assert the absolute approximation (8) when $\Delta>0$.

**Theorem 5.** Write $H_L=L^{1/8}$. Take $m=\lceil10 H_L\rceil$ equally spaced samples of the real completed $X$ on $[1,3/2]$, with absolute errors at most $2^{-5H_L\log L}$. Reflect these samples evenly and use their interpolating polynomial in (7). With this change, (12) and the conclusion $\mathcal B_L\to0$ under RH still hold. Thus the same upper $\mathcal B_{n^2}\le1$ at arbitrarily late indices is sufficient. There are $O(L^{1/8})$ real inputs of $O(L^{1/8}\log L)$ bits of accuracy, with degree less than $2m$ before root selection. The result gives no bound on the complexity or conditioning of root isolation and evaluation at these parameters. No numerical replay is claimed for this version.

### Locating clusters with the smaller interpolant

Use (6) for $X$ at $r=4R+8$, $B=\lceil10R\rceil$. The real positive bound in §5 gives by Stirling
$$
 \log X(B)\le(B/2)\log B+O(B)=(15/2+o(1))H_L,
$$
since $R=12H_L/\log L$. The log of the remainder bound divided by $H_L$ is at most $15/2+20\log(2/5)+o(1)<-10$ eventually. By the Lagrange estimate in §3 the logarithmic amplification of input errors is at most $(5/2+o(1))H_L\log L$. As $5\log2>5/2$, the new polynomial $P_X$ satisfies
$$
 \max_{|w|\le 4R+8}|P_X(w)-X(w)|\le e^{-10H_L}
$$
eventually, uniformly over the allowed errors.

We need a better lower bound than (10). For $|w|\le3R$ at distance at least $L^{-6}$ from the true sites,
$$
 |X(w)|\ge\exp(-O(R+\log^2 L))=\exp(-o(H_L)).                    \tag{14}
$$
By reflection it suffices to take $\Re w\ge0$. For $0\le\Re w\le1$ use the local reciprocal estimate [Analysis (18)](https://github.com/HMarcusWH/zeta-23-lean/blob/6a447779cdcfbeb2d7513f2f4e2993065aeb4244/research/step4-local-20261212/dual/analytic/Analysis.md) on $F$. Its required distance $L^{-8}$ is smaller. For $\Re w\ge1$ use absolute convergence of the reciprocal Dirichlet series and $|(s-1)/s|\ge1/3$. Now $X(w)=\pi^{-s/2}\Gamma(1+s/2)sF(w)$. The gamma factor costs at most $O(R)$ in the lower logarithmic bound. Indeed for $a\ge1$, the [gamma product](https://dlmf.nist.gov/5.8#E3) gives
$$
 \frac{|\Gamma(a+it)|}{\Gamma(a)}
 =\prod_{k\ge0}\left(1+\frac{t^2}{(a+k)^2}\right)^{-1/2}
 \ge \sqrt{\frac{\pi |t|}{\sinh(\pi |t|)}} ,
$$
using the value at zero by continuity, and $\Gamma(a)\ge\int_1^2 e^{-2}\,du$. This proves (14).

Repeat the disk construction of §5 with radii between $L^{-6}$ and $2L^{-6}$. The strict boundary comparison and Rouché's theorem show that each selected component contains equal numbers of true and polynomial roots, counting multiplicity. There are no additional polynomial roots through $2R$ by (14). Each component has diameter $O(L^{-6}R\log(2R))<L^{-5}$ eventually. Hence the retained roots admit an injection into the true multiset with distances below $L^{-5}$. Every fixed true site and all its copies occur in this matching eventually, since $R\to\infty$. A component crossing the cutoff need only match a subset of its roots. In the region $\Re p>c$ for any fixed $c>0$, the matching can respect both symmetries by matching in one quadrant and reflecting. No matching is needed as an input to the test.

### Why these errors suffice for signs

All retained roots have $|\Im\lambda|>4$ eventually, and their inverse-square mass is uniformly bounded by the matching. Under RH, $|\Re\lambda|\le L^{-5}$. Formula (2), or its product proof for either sign of the real part, then gives $V_0=o(1)$ uniformly on $[1,3]$. In general (7) has upper rate at most $\Delta$ by the same estimates. The roots matched to any fixed pair with positive displacement are coherent. For $|\lambda-p|\le L^{-5}$ one has
$$
 e^{\lambda L}A(\lambda)^2
    =e^{pL}A(p)^2(1+o(1)),
$$
by the $O_p(K+1)$ bound for the logarithmic derivative of $A$ near $p$. Their factors $e^{\pm\lambda x}$ are also uniformly close to the fixed factors. If $\Delta>0$ is attained, the fixed leading pair and the estimate for the high tail in §1 therefore apply to $V_0$ as well. In detail the perturbation costs at most $e^{L^{-4}}$ in the growing factor, and for the tail one may use any fixed radius larger than $|p_*|$ avoiding true sites. The finitely many remaining smaller displacements and larger moduli lose the same exponential factors as before. This proves (12) in this case.

If the supremum is unattained, use the construction of §6 with the following adjustments. Take $c>0$ arbitrarily close to $\Delta$ and put
$$
 D'_c=\sum_{\delta>c,\ \gamma>0} m_p\pi/\gamma .
$$
The density bound in §1 includes multiplicities, so $D'_c\to0$. Take $8D'_c<2$ and let $p_*=\delta_*+i\omega$ be a true site of least positive ordinate in that set. Annihilate the retained polynomial roots matched to **other** sites in this set, including the reflected partners as in §6. Use their actual polynomial displacements and ordinates for the two-point probabilities. Their symmetric convolution is supported in $[-2D'_c,2D'_c]$ by the matching. At the fixed target $p_*$ the multiplier stays bounded away from zero. For any fixed finite portion, all factors converge to the nonzero factors in §6, with repetitions according to multiplicity. The remaining factors differ from one by $O_{p_*}(1/\gamma)$ uniformly, with summable tails. Compact support also gives a uniform bound for the derivative of these multipliers near $p_*$. Thus the whole matched target cluster contributes coherently, with a common nonzero multiplier up to $o(1)$, even if a repeated root splits. The unused sites of true displacement in absolute value at most $c$ cost $O(e^{cL+o(L)})$.

The remaining interval of integration has length $2-4D'_c>2D'_c\ge2\pi/\omega$. The proof using (13) and Jensen therefore gives the lower rate $\delta_*$ for either sign after taking the $r$th root. Sending $c\uparrow\Delta$ proves (12) and Theorem 5. The smaller input count concerns this rate and the cofinal decision only. No upper at unbounded lengths has been established.
