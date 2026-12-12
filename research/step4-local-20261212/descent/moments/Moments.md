# How much joint Euler-product information can the signed contour test use?

## 1. A coupled obstruction

For the true zeta function the signed contour test remains open. Here we compute how sensitive it is to **deletions of genuine Euler factors**. These changes preserve complete multiplicativity, nonnegative integer coefficients, the open-strip divisor, and positivity of the Dirichlet moment matrices, even with separate domination by the original matrices. The worst change has the same logarithmic size up to $o(K)$ for **every** normalized linear combination of early observations. One comparison makes every odd observation large and positive.

The examples have an explicit limitation. They violate the exact zeta functional equation and delete some coefficients of the integer counting measure. The comparison at each length is a different function. It gives a stop condition for a proposed uniform Gram relaxation. It makes no claim that these functions are alternative zeta functions.

Use the signed contour convention, repeated here. All logarithms are natural. Put
$$
 K=\lfloor L/\log L\rfloor,\quad J=\lceil\sqrt L\rceil-1,\quad b=\lceil\log L\rceil,\quad
 T=4bL,\quad \sigma=1/2+1/b,\quad w_k=\sigma+2\pi i k/T,
$$
$$
 M=(2K)!(\pi/L)^{2K},\qquad
 A(w)=\frac{M(w^2-1/4)}{w\prod_{\ell=1}^K(w^2+(2\pi\ell/L)^2)},\qquad
 N=\left\lceil\frac{12 L^{1/8}T}{2\pi\log L}\right\rceil .
$$
For a Dirichlet series $Z$ used below write $s=1/2+w$ and
$$
 C_Z(w)=-Z'(s)/Z(s)-1/(w^2-1/4),\qquad
 S_j[Z]=\frac1T\sum_{|k|\le N} C_Z(w_k)(-w_k^2)^j A(w_k)^2
                  \big(e^{w_k L}+e^{-w_k L}-2\big),\quad 0\le j\le J.
 \tag{1}
$$
This uses only $\Re s>1$. The pole correction is the same in both evaluations.

Fix $0\le\alpha<1/2$. Let $\epsilon_L=\exp(-\alpha L-L^{3/4})$, and let $\mathfrak D_L$ consist of sets of ordinary primes satisfying
$$
 e^{L-32K}<p\le e^L,\qquad
 \sum_{p\in D,\ p\le x}\log p\le \epsilon_L x\quad(x\ge1).
 \tag{2}
$$
Use only sufficiently large real $L$, so $L-32K>L/2$. Define
$$
 Z_D(s)=\zeta(s)\prod_{p\in D}(1-p^{-s}),\qquad
 B_L=e^{L/2}M^2\,2^{4K}.
$$

**Theorem.** Uniformly in real coefficients with $\sum_{j=0}^J |a_j|=1$,
$$
 \boxed{\quad
 \log\sup_{D\in\mathfrak D_L}
 \left|\sum_{j=0}^J a_j\big(S_j[Z_D]-S_j[\zeta]\big)\right|
 = \log B_L-\alpha L+o(K).\quad}                                  \tag{3}
$$
Here
$$
 \log B_L=L/2-4K\log\log L+4K\log(4\pi/e)+o(K).
$$
A single list of $J+1$ sets, chosen independently of the coefficients, attains the logarithmic lower bound. At $\alpha=0$, **each** of the constructed sets satisfies
$$
 S_j[Z_D]=(-1)^{j+1}\exp(\log B_L+o(K))\qquad (0\le j\le J).             \tag{4}
$$
In particular allowing $L^{1/4}$ exceptional indices cannot restore a subexponential upper for this comparison class. In contrast the perturbations at the input nodes satisfy
$$
 \sup_{\Re w\ge \sigma}|C_{Z_D}(w)-C_\zeta(w)|\le
           \exp(-\alpha L-K+o(K)) .                                \tag{5}
$$
Every fixed number of derivatives obeys the same bound.

### What the comparisons preserve

The coefficients of $Z_D$ are $a_D(n)=\mathbf1_{(n,\prod_{p\in D}p)=1}$, and the coefficients of $-Z_D'/Z_D$ are $\Lambda_D(p^k)=\mathbf1_{p\notin D}\log p$ with all other terms zero. Thus both the divisor identity $\Lambda_D*a_D=(\log n)a_D(n)$ for Dirichlet convolution and all the local prime-power recurrences hold with these coefficients. For any finite vector of functions $v(n)$ for which the sums converge absolutely,
$$
 0\preceq\sum_n c_D(n)v(n)v(n)^*\preceq\sum_n c(n)v(n)v(n)^*,
 \qquad(c_D,c)=(a_D,1)\ \text{or}\ (\Lambda_D,\Lambda).
$$
This includes the frequency and derivative moment matrices on an absolute-convergence line. The inequality does not assert equality with the full moment data. The factor $(s-1)Z_D(s)$ is entire of order one, since the finite product is of exponential type and all the ordinary open-strip zeros persist. Its open-strip zeros agree exactly, including multiplicity. There are additional zeros on $\Re s=0$.

By partial summation in (2), $\sum_{p\in D}1/p\ll\epsilon_L$, using $\log p>L/2$ and $\int_1^{e^L}dx/x=L$. Consequently the residue at one differs from one by $O(\epsilon_L)$ and $\sum_{n\le x}(1-a_D(n))\ll x\epsilon_L$ for every $x$. Even the change of prime-power counts satisfies
$$
 0\le\sum_{n\le x}(\Lambda(n)-\Lambda_D(n))
       \ll x\exp\big(-(\log x)^{3/4}/2\big)
$$
uniformly. For $x\le e^L$ use (2), since second powers of deleted primes exceed $e^L$. For $x\ge e^L$ use $\#D\le 2\epsilon_L e^L/L$ and bound the log weight per prime by $\log x$. The desired comparison follows since $e^{L-y}y\exp(y^{3/4}/2)$ decreases for $y=\log x\ge L$ eventually. Finally
$$
 C_{Z_D}(w)-C_\zeta(w)=-\sum_{p\in D}\frac{\log p}{p^s-1}.
$$
At $\Re s\ge1+1/b$ its absolute value is $\ll L\epsilon_L\exp(-(L-32K)/b)$, proving (5). For fixed derivative order $m$ the power series expansion of each summand costs at most an additional $O_m(L^m)$.

## 2. Passing between the sampled and physical responses

Take $f_j=(d/dt)^j((d/dt)^2-1/4)\sin^{2K}(\pi t/L)$ extended by zero from $[0,L]$. Put
$$
 R_j(x)=\int f_j(t)f_j(t+x)\,dt,\qquad
 \Psi_j(w)=\int e^{-wt}f_j(t)\,dt=w^j(1-e^{-wL})A(w).
$$
The last identity is [Orders §2](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/spectral/jet/Orders.md). The bilateral transform of $R_j$ is $\Psi_j(w)\Psi_j(-w)$. The function is real and even and its first two derivatives and its value have sup norm $O(L)$ since the absolute Fourier coefficient sum of the sine power is one and its maximum angular frequency $\Omega=2\pi K/L$ tends to zero. The endpoint vanishing orders justify ordinary differentiation. In particular
$$
 S_j[Z_D]-S_j[\zeta]=-\sum_{p\in D}(\log p)p^{-1/2} R_j(\log p)+o(1).
 \tag{6}
$$
All errors here are uniform over $D,j$.

For detail, if a causal measure $\mu$ has transform $C_Z$, use $H_j(x)=\int f_j(t)(\mu*f_j)(t+x)\,dt$. Its transform is the product in (1). For $Z=\zeta$ or $Z_D$ the measure is the prime-power atoms of weights $\Lambda_Z(n)/\sqrt n$ at $\log n$ minus the density $e^{x/2}-e^{-x/2}$ on the positive half-line. At $\sigma_0=1/2+1/(2b)$ the weighted variation is $O(b^2)$ by the integral comparison for $\sum(\log n)n^{-1-1/(2b)}$. Thus $|H_j(x)|\ll b^2 L e^{\sigma_0(x+L)}$, and $H_j(x)=0$ for $x<-L$. Periodizing $e^{-\sigma x}H_j(x)$ with period $T$ at zero costs $O(b^2L e^{-(2-\sigma_0)L})$ from positive translates. The Fourier series converges absolutely. Indeed at $|t|>R=12L^{1/8}/\log L$, the two tails of the sum in (1) with $w=\sigma+it$ are bounded together by
$$
 O\left(b^2 e^{\sigma L} M^2 R^{2J+3-4K}(1-\Omega^2/R^2)^{-2K}\right)
 =o(1).
$$
Use $|w^2+\omega^2|\ge |w|^2-\Omega^2$ for the denominator factors and the decreasing power integral from $R$. By Stirling the logarithm of this bound is at most $(1+4\log(2\pi/(12e))+o(1))K$ with negative coefficient. Subtract the two values at zero and use $p^2>e^L$ for every deletion. This proves (6).

For a normalized linear combination, (5) also gives the upper bound in (3) directly on the sampled grid. Indeed $|w_k|\ge \sigma$ and
$$
 |w_k|^{2j}|A(w_k)|^2\le
 4M^2 |w_k|^{2j+2-4K}(1-\Omega^2/\sigma^2)^{-2K}
 \le M^2\,2^{4K}\exp(o(K)).
$$
The factors $e^{L/b}$ from the exponential and $e^{-K+o(K)}$ from (5) cancel to within $\exp(o(K))$. The node count is polynomial.

## 3. Exposing a pole by a small shift

Use a real parameter $d$ with $1/L\le\lambda=1/2-d\le3/L$. We show
$$
 \sum_{n\ge2}\Lambda(n)n^{-1/2-\lambda}R_j(\log n)
       =\mu(d)(-d^2)^j+O(B_L e^{-6K}),\qquad
 \mu(d)=(e^{dL}+e^{-dL}-2)A(d)^2.                                \tag{7}
$$
In particular $\mu(d)=B_L\exp(o(K))$ uniformly. This last assertion follows directly from the product for $A$, since $|d^2-1/4|\asymp 1/L$, $d=1/2+O(1/L)$ and $K\Omega^2=o(K)$.

Use the actual zeta explicit formula once here. For a test $\varphi$ compactly supported away from zero in $x>0$, with two continuous derivatives, its positive-half-line form is
$$
 \sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\varphi(\log n)
 =\int_0^\infty(2\cosh(x/2)-k(x))\varphi(x)\,dx
   -\sum_p m_p\int_{\mathbb R}e^{px}\varphi(x)\,dx,\qquad
 k(x)=\frac{e^{x/2}}{e^x-e^{-x}}.
 \tag{8}
$$
In (8) only, $p=\rho-1/2$ runs over distinct centered nontrivial zeros with multiplicity $m_p$. This normalization follows from [the compact formula and jump kernel, §2](https://github.com/HMarcusWH/zeta-23-lean/blob/45fb1d66755958bf5b1eb91840dc40c7f8334e84/research/step4-local-20261212/blocks/literature.md). Equivalently symmetrize the test, apply the compact explicit formula, and divide by two. Smoothing and two integrations by parts justify the stated regularity by the ordinary zero count.

Choose smooth $\chi=0$ for $x\le1/5$ and $\chi=1$ for $x\ge1/2$. Insert $\varphi=\chi e^{-\lambda x}R_j(x)$. The prime samples are unchanged by $\chi$. The growing pole contributes the full bilateral integral at $d$ with $O(L)$ error since $d$ stays positive and bounded away from zero. The other pole and $k$ cost $O(L)$. For a centered zero $p$ with $\Re p\le\lambda$, integrate twice by parts against $e^{(p-\lambda)x}$ to bound the site integral by $O(L^2/|p|^2)$. For $\Re p>\lambda$ complete to the bilateral integral and bound the omitted piece with $1-\chi$ in the same way, since $x\le1/2$ there. The complete transform is
$$
 ((-(p-\lambda)^2)^j)(e^{(p-\lambda)L}+e^{-(p-\lambda)L}-2)A(p-\lambda)^2.
$$
Since $|\Im p|>4$, $\sum_p m_p/|p|^2<\infty$ and $\Re(p-\lambda)\le d$, the sum of absolute values with multiplicity over these complete transforms is
$$
 \ll e^{L/2} M^2\,4^{2J+4-4K}(1-\Omega^2/16)^{-2K}
 \le B_L\exp((-4\log 8+o(1))K).
$$
Here $|p-\lambda|\asymp|p|$. This proves (7) since $B_L=e^{L/2+o(L)}$. The same proof at $\lambda=0$ gives zero growing-pole contribution after completion, because $A(1/2)=0$. Completing the subtracted density in §2 costs only $O(L)$ as well. Hence
$$
 \max_{j\le J}|S_j[\zeta]|\ll B_L e^{-6K}.                           \tag{9}
$$
This saving is exponential in $K$ but too small to prove the needed bound at scale $L$.

## 4. Localizing to a final slab and selecting actual primes

The last $32K$ units of log length suffice to reproduce the main term in (7). For $0\le z\le L$,
$$
 |R_j(L-z)|\le C L\left(\frac{\pi z}{2L}\right)^{4K-2j-4}.            \tag{10}
$$
In fact the $r$th derivative of the sine power, $r=j$ or $j+2$, has absolute value at most $\Omega^r |\sin(\pi t/L)|^{2K-r}$ by assigning the differentiations to the $2K$ factors. Apply this at $t$ and $z-t$, using midpoint parity and $t(z-t)\le z^2/4$.

For the part with $\log n\le L-32K$, group $z=L-\log n$ into intervals $[u,u+1)$ starting at $32K$. In each interval the sum of the absolute weighted terms on the left of (7) is
$$
 \ll L^2 e^{d(L-u)}
       \left(\frac{\pi(u+1)}{2L}\right)^{4K-2j-4}.
$$
Use $\Lambda(n)\le L$ and the number of integers $n\le e^{L-u}$. The log derivative of this bound in $u$ is at most $-d+4K/(u+1)<-1/4$ eventually. At $u=32K$ the log ratio to $B_L$ is at most $(-16+4\log(4e)+o(1))K<-6K$ for large $L$. Higher prime powers in the whole range cost $O(L^3)$ since $|R_j|\ll L$ and $\sum_{p\le e^{L/2}}\log p/p=O(L^2)$ even using all integers. Therefore, with ordinary primes again denoted by $p$,
$$
 \sum_{e^{L-32K}<p\le e^L} (\log p)p^{-1/2-\lambda}R_j(\log p)
       =\mu(d)(-d^2)^j+O(B_L e^{-6K}).                             \tag{11}
$$

For a fixed $d$ let $\theta=\epsilon_L/L^2$. Within this same slab delete primes in increasing order with target fractions $\theta p^{-\lambda}$. Whenever the cumulative discrepancy
$\sum (\log p)(\mathbf1_{p\in D}-\theta p^{-\lambda})$
before processing a prime is nonpositive, delete that prime. Otherwise keep it. The discrepancy on every prefix stays between $-L$ and $L$ by induction. This gives (2) since the target prefix mass is at most $\theta x L$ and $L=o(\epsilon_L e^{L-32K})$. Partial summation against $x^{-1/2}R_j(\log x)$ costs $O(L^2 e^{-(L-32K)/2})$ for this discrepancy by the derivative bound on $R_j$. Equations (6) and (11) now yield
$$
 S_j[Z_D]-S_j[\zeta]=-\theta\mu(d)(-d^2)^j+
                    O(\theta B_L e^{-5K}).                         \tag{12}
$$
All negligible absolute errors are absorbed since $\theta B_L e^{-5K}=\exp((1/2-\alpha)L+o(L))\to\infty$. This calculation is uniform on the range of $d$. For $\alpha=0$ the leading term dominates (9), proving (4).

## 5. Exact minimax calculation for mixing the orders

Take $m=J$ and choose $m+1$ parameters by
$$
 z_r=-d_r^2=-1/4+(1+r/m)/L,\qquad 0\le r\le m.
$$
They lie in the range of (7) for sufficiently large $L$, since $1/2-d_r=(1+r/m)/(L(1/2+d_r))$. For $P(z)=\sum_{j=0}^m a_j z^j$ set $\|P\|_1=\sum |a_j|$. The exact leading-response minimax value is
$$
 \min_{\|P\|_1=1}\max_r|P(z_r)|=\rho_m,\qquad
 \rho_m^{-1}=\sum_{r=0}^m|\ell_r(1)|,\qquad
 \ell_r(z)=\prod_{q\ne r}\frac{z-z_q}{z_r-z_q}.
 \tag{13}
$$
Indeed every coefficient of $\ell_r$ has sign $\sigma_r=(-1)^{m-r}$ since the nodes are negative and increasing. Interpolation gives $\|P\|_1\le\max_r|P(z_r)|\sum_r|\ell_r(1)|$. Equality is attained by $P=\rho_m\sum_r\sigma_r\ell_r$, which has positive coefficients. The spacing $1/(mL)$ gives
$$
 \rho_m^{-1}\le(5mL/4)^m\,2^m/m!,
 \qquad \log(1/\rho_m)=O(\sqrt L\log L)=o(K).
$$
For any coefficients pick a row with $|P(z_r)|\ge\rho_m$ and use the deletion set from (12) at $d_r$. The signed error in their normalized sum is still at most $O(\theta B_L e^{-5K})$, whereas the absolute leading term is at least $\theta B_L\exp(-o(K))$. This proves (3). The selected row may depend on the coefficients. The conclusion is about absolute sensitivity for arbitrary mixtures and about the positive side for the odd original observations in (4).

### Encabulator replay

The reduced LP has variables $a_0,\dots,a_m,y$ and $m+1$ slacks, all nonnegative. Minimize $y$ with $\sum a_j=1$ and
$$
 y-\sigma_r\sum_{j=0}^m a_j z_r^j-s_r=0\qquad (0\le r\le m).
$$
The interpolation weights $|\ell_r(1)|$ give the lower bound by evaluating $P(1)=1$ in the interpolation formula. The extremizing coefficients above and zero slacks attain it. Thus the reduced nonnegative LP gives the same optimum as the absolute game on **all real coefficients** in (13).

Use [moments.py](moments.py) with a clean checkout of [Encabulator bdcc87b](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/bdcc87bf08c3b0f2e1549ead2be6b9d8256e7884), Python 3.12 and Node 24.

~~~sh
python3 -IB moments.py /absolute/path/to/Encabulator /fresh/output/path
~~~

For $L=n^2$, $n=4,\ldots,11$, the script constructs the expected rational minimax values and witness points before invoking the planner. Node, Python and optimized Python each admitted all eight goals and rejected all eight changed goals. The first value is $1/227809$ and the eighth is $256/4096708210223018950263741475897$. See [moments.txt](moments.txt) for all values and proof hashes. These are finite checks of the interpolation calculation only. The asymptotic slab construction does not use or require primality searches at the finite LP lengths.

## 6. How much of the actual final interval can be discarded?

There is a separate reduction for the **unmodified** arithmetic data. One can omit a terminal portion of the prime-power sum with a rigorous absolute error. Let
$$
 a_0=(2/\pi)L^{7/8},\qquad
 H_j(a)=\sum_{e^{L-a}<n\le e^L}\frac{\Lambda(n)}{\sqrt n}R_j(\log n).
$$
Uniformly for $c a_0\le a\le C a_0$ with any fixed $0<c<C$, and all the early orders,
$$
 \boxed{\quad (-1)^j H_j(a)>0,\qquad
 \log|H_j(a)|=4K\log(a/a_0)-a/2+o(a_0).\quad}                       \tag{14}
$$
In particular at $a=a_0(1+\eta a_0/K)$ with fixed $\eta$, the rate divided by $a_0$ tends to $4\eta-1/2$. For $\eta<1/8$ we may delete this entire part with error tending to zero. For $\eta>1/8$ the raw contribution diverges in magnitude. This identifies a threshold for discarding the prime terms without compensation. It does not preclude joint cancellation with a continuous main term. This is a reduction in the input range of a direct prime sum, with no speedup claimed over the right-line quadrature in (1).

**Endpoint calculation.** Put $q=2K$, $x=\pi t/L$, $s(t)=\sin^q x$, and write $(q)_r=q(q-1)\cdots(q-r+1)$. For $0<t\le C a_0$ and $0\le r\le J+2$ one has
$$
 D^r s(t)=(1+o(1))(\pi/L)^r(q)_r\sin^{q-r}x\cos^r x .
 \tag{15}
$$
Here $D$ in $D^r$ denotes differentiation. To see the uniformity, label the $r$ differentiations, and group assignments to the $q$ factors by the partition of labels that hit the same factor. Assignments with all factors distinct give the displayed main term. If $h_b$ blocks have size $b\ge2$, the relative contribution in absolute value is bounded by
$$
 \prod_{b\ge2}\frac1{h_b!}
 \left(\frac{r^b(\tan x)^{2\lfloor b/2\rfloor}}{b!(q-r)^{b-1}}\right)^{h_b}.
$$
Indeed the number of such partitions is at most $\prod r^{bh_b}/((b!)^{h_b}h_b!)$, and assigning distinct factors to the blocks saves a factor at least $(q-r)^{b-1}$ per size-$b$ block compared with $(q)_r$. A factor hit $b$ times contributes a sine or cosine according to parity, giving the indicated tangent power. Summing all nondistinct patterns costs at most
$$
 \exp\big(O(r^2\tan^2 x/(q-r))\big)-1=o(1)
$$
since $r/(q-r)\to0$ and $r^2\tan^2 x/(q-r)\ll(\log L)L^{-1/4}$.

The ratio $D^{j+2}s/D^j s$ tends uniformly to positive infinity by (15) since $q/a_0\to\infty$. Thus $f_j$ is positive on the specified left endpoint interval and is $(1+o(1))D^{j+2}s$ there. Reflection gives $f_j(L-t)=(-1)^j f_j(t)$. In the convolution for $R_j(L-z)$ with $0<z\le C a_0$, replace $\sin x$ by $x$ and $\cos x$ by one in (15) at the cost of a factor $\exp(O(q a_0^2/L^2))=\exp(o(a_0))$. The beta integral with $r=j+2$ gives
$$
 (-1)^j R_j(L-z)=
 \exp(o(a_0))(\pi/L)^{2q}
       \frac{(q!)^2 z^{2q-2r+1}}{(2q-2r+1)!}.
$$
In particular for $a-1\le z\le a$ its log magnitude is
$4K\log(\pi a/(2L))+o(a_0)$ by Stirling. Changing $z$ by one there costs $O(K/a_0)=o(a_0)$ and $J\log L=o(a_0)$.

The prime number theorem on the fixed-ratio interval $[e^{L-a},e^{L-a+1}]$ now gives the lower bound for $|H_j(a)|$ with exponent
$(L-a)/2+4K\log(\pi a/(2L))+o(a_0)$. There is no cancellation between the terms. For the upper bound use (10) as in §4 on unit intervals of $z$ from zero through $a$, with $d=1/2$. The upper envelope $e^{(L-u)/2}(u+1)^{4K-2j-4}$ increases there since $a=o(K)$. The number of intervals costs only $O(\log L)$ in the logarithm. This gives the matching upper exponent. Finally $4K\log(\pi a_0/(2L))=-(K/2)\log L=-L/2+O(\log L)$, proving (14).

## 7. Conditional transfer from the real-multiplicity history theorem

This corollary uses a different support range from (2). It is **conditional on the history theorem for real perturbations** in [History §§1–4](../multi/History.md). No part of §§1–6 here depends on that theorem. We state the entire input needed for the transfer.

Let $L=n^2$, $H=L^{3/4}$, and for $M=m^2$, $3\le m\le n$, use the corresponding probes and correlations $R_{M,j}$ at length $M$, $0\le j<m$. For $x>1$ set
$$
 g_{M,j}(x)=\sum_{k\ge1}x^{-k/2}R_{M,j}(k\log x).
$$
Suppose there is a number $b_L=\exp(L/2-o(L))$ such that for every $v\in[-1,1]^n$ some real prime weights $|\delta_p|\le e^{-H-\sqrt L}$ supported on $H<\log p\le L$ give
$$
 \sum_p\delta_p(\log p)g_{M,j}(p)
   =\begin{cases}0&m<n,\\ b_L v_j&m=n.\end{cases}                   \tag{16}
$$
Under (16) there are two sets $D_1,D_2$ of genuine primes in this same interval such that the **exact physical** causal observations satisfy
$$
 Z_{M,j}[Z_{D_1}]-Z_{M,j}[Z_{D_2}]
   =\begin{cases}0&m<n,\\ b_L v_j&m=n\end{cases}
     +O(L^2 e^{-H/2}).                                             \tag{17}
$$
Here $Z_{M,j}[Z_D]$ denotes the value at zero of the correlation with the causal convolution of multiplier $C_{Z_D}$ as in §2. There is no contour truncation error in (17). The error bound is per entry and uniform in $m,j,v$. Both products have the complete multiplicativity, entire continuation and open-strip zeros described in §1. Each satisfies
$$
 \sup_{\Re w\ge1/2}|C_{Z_{D_i}}(w)-C_\zeta(w)|\ll L^2e^{-H},
$$
where the difference on the boundary uses the finite Euler-factor expression.

**Proof.** Apply the prefix rounding rule of §4 separately to the fractions $\max(-\delta_p,0)$ and $\max(\delta_p,0)$ to form $D_1,D_2$, omitting primes of target fraction zero. The discrepancy for each list against its target in log weights is at most $L$ on every prefix. On $x\ge e^H$ this gives
$\sum_{p\le x,\ p\in D_i}\log p\le L+L x e^{-H-\sqrt L}$. Partial summation against $1/(x-1)$ through $e^L$ proves the contour bound. For $M\le H$ the functions $g_{M,j}$ vanish on this range. For $M>H$, the correlation and its derivative are $O(L)$ since then $M\to\infty$. The supremum plus total variation of $g_{M,j}$ on $[e^H,e^L]$ is $O(L e^{-H/2})$. Indeed bound the derivative by $O(L)\sum_{k\ge1}k x^{-1-k/2}$ and integrate. The zero extensions produce no jump. Partial summation against the two rounding errors proves (17), with the displayed order of subtraction because deletion reduces each Euler multiplicity. This uses all powers of every affected prime.

Equation (17) gives approximate agreement **between the two products** at every earlier square. Neither is required to reproduce every earlier zeta value. The distinction is essential even for exact data. Suppose a nonempty deletion list in this range affects a prime at log height below $(n-1)^2$. Take the smallest deleted prime and the first square $M$ strictly above its logarithm. Then every contributing deletion lies at distance at most $2\sqrt M$ below $M$ and only first powers occur. By (15) at length $M$, $R_{M,0}$ is strictly positive on that terminal interval apart from its endpoint. At least one deletion contributes strictly, so that comparison cannot agree exactly with the unmodified order-zero observation there. Thus prefix rounding does not transfer exact earlier equality with zeta.

## 8. What remains

The original transfer uses every single Euler factor and the exact gamma normalization. The deleted products retain positive moment data and an unchanged open-strip spectrum while changing the signed test by almost its full absolute scale. Any proof based on positivity and continuation must therefore identify the input excluding these ordinary finite deletions. The exact functional equation supplies such a distinction, but the signed bound for the actual observations at arbitrarily late lengths remains open.
