# An unconditional negative bias and a nonzero coprimality loss

**S5.P12 · Real Gaussian on the actual rough labels · 12 December 2026**

At the project's exact moving roughness cutoff there is a real, nonnegative Gaussian weight supported entirely inside the complete shells whose signed Möbius sum is eventually negative and grows faster in magnitude than every power of $\log Z$. Its coprime square loses a fixed asymptotic fraction of about **4.0113%**. The resulting lower bound on the actual unweighted negative cell energy rules out polylogarithmic bounds even if RH holds. The growth in this result is subpower and allows the original $Z^\epsilon$ target.

The analytic inputs are the [prime number theorem](https://dlmf.nist.gov/27.2#E3) and [Platt–Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=1). Only verification through height $10^6$ is needed for the unshifted weight. Section 5 removes this finite verification from the original energy bound and from the filtered version of the coprime limit. There is no assumption on zeros above that height. These are paper estimates with external inputs.

## 1. The test and the estimates

Use the notation of *Divisibility*, $T=\log Z$, $y=\lceil\log_2 Z\rceil^2$, $Y=\log y$, and $\mu_y$ the Möbius function restricted to integers with every prime factor above $y$. Take
$$
 c=0.995,\qquad d=0.001,\qquad \nu=10^{-8},\qquad
 \chi(x)=\max(0,\min(1,2-|x-c|/d)).
$$
The real weight is
$$
 w(n)=\frac{\chi(\log n/T)}{\sqrt{2\pi\nu T n}}
       \exp\left(-\frac{(\log n-cT)^2}{2\nu T}\right).
$$
It is supported in $[Z^{0.993},Z^{0.997}]$, inside the complete shells at all sufficiently late horizons. Define
$$
 A=\sum_n\mu_y(n)w(n),\qquad
 C(u)=\sum_{m,n}\mu_y(m)\mu_y(n)w(m)w(n)(1-u)^{\omega((m,n))}.
$$
As in *Gaussian*, $C(0)=A^2$, $C(1)=\sum_{m,n}\mu_y(mn)w(m)w(n)$. This square permits pairs in different complete shells.

Put
$$
 h=\log\frac{2}{c\log2},\qquad
 B=c(1+h),\qquad
 J=\int_1^\infty \frac{e^{-2ht}}{t}\,dt .
$$
Then $h\approx1.064673$, $B\approx2.054349$, $J\approx0.04093962$. We prove
$$
 \boxed{A=-\exp((B+o(1))T/Y),\qquad
 \frac{C(u)}{A^2}\longrightarrow e^{-uJ}\quad (|u|\le2).} \tag{1}
$$
The convergence is uniform on the closed complex disc. In particular $C(1)/A^2\to0.95988708\ldots$. By the marked polynomial identity in *Gaussian* (4), for each fixed $r\ge0$,
$$
 \frac1{A^2}\sum_{\substack{q\ {\mathrm{squarefree}}\\\omega(q)=r}}
       \left|\sum_{q\mid n}\mu_y(n)w(n)\right|^2
       \longrightarrow J^r/r!.
$$
Thus the common-prime correction on these weights cannot be discarded with a vanishing relative error. The earlier maximizer and the complex variance in *Gaussian* are different tests.

## 2. A real stationary point to the right of the line

Put $P_y(s)=\prod_{p\le y}(1-p^{-s})^{-1}$ and
$$
 \Phi(s)=cT(s-1/2)+\nu T(s-1/2)^2/2+\log P_y(s).
$$
For real $v$ in a fixed bounded set, $\sigma=1/2+v/Y$ and $0\le r\le3$,
$$
 (-1)^r(\log P_y)^{(r)}(\sigma)
 =\left(\frac{2e^{-v}}{\log2}+o(1)\right)T Y^{r-1}. \tag{2}
$$
Indeed the first prime powers give $\sum_{p\le y}p^{-\sigma}(\log p)^r$. Partial summation with the prime number theorem yields the asymptotic $y^{1-\sigma}(\log y)^{r-1}/(1-\sigma)$ uniformly in these $\sigma$. One may first discard $p\le\sqrt y$ by absolute summation and use the uniform prime-count error above $\sqrt y$ in partial summation. The remaining powers cost $O_r(1+Y^{r+1})$ by summing $p^{-2\sigma}(\log p)^r$ over integers and bounding the higher geometric tail. Here $\sqrt y=T/\log2+O(1)$.

It follows from (2) and strict convexity that there is a unique real $\alpha>1/2$ with $\Phi'(\alpha)=0$ and
$$
 \alpha=1/2+(h+o(1))/Y,\qquad
 \Phi(\alpha)=(B+o(1))T/Y,\qquad V=\Phi''(\alpha)\sim cTY. \tag{3}
$$
For existence, use the opposite signs of $\Phi'$ at $v=h\pm\epsilon$ for any small fixed positive $\epsilon$. In (3) the contribution of the quadratic term to the real value is $O(T/Y^2)$.

## 3. Localizing both integrals

The uncapped Gaussian gives Mellin integrands $e^{\Phi(s)}/\zeta(s)$ and
$$
 \frac{e^{\Phi(s)+\Phi(t)}}{\zeta(s)\zeta(t)}
 R_y(s,t;u),\qquad
 R_y(s,t;u)=\prod_{p>y}\left(1-u\frac{p^{-s-t}}{(1-p^{-s})(1-p^{-t})}\right).
$$
Use the single and double lines at 2 with the usual factors $(2\pi i)^{-1}$ for each integral. This is the Euler identity in *Gaussian* (5). Omitting the cap in each sum costs $O(e^{-15T})$. In fact, for $|\log n-cT|\ge dT$ half the Gaussian saves $\exp(-d^2T/(4\nu))=e^{-25T}$. The other half times $n^{1/2}$ has sum $O(e^{3T})$ by completing the square after grouping $\log n$ in unit intervals. This pays even for $|(1-u)^{\omega((m,n))}|\le mn$ on the contributing pairs.

The integral at 2 may be truncated at heights $\pm10^6$, then moved horizontally to $\alpha$ with exponentially small error. On the horizontal sides the quadratic term in the real exponent contributes at most $-4999T$, while the linear part is at most $1.5T$. The tails on the original line satisfy the same Gaussian bound after integration up to constant factors. By the cited verification $1/\zeta$ is holomorphic throughout the finite rectangle $\alpha\le\Re s\le2$, $|\Im s|\le10^6$. Its supremum there is $O(Y^M)$ for some fixed $M$, since the closed rectangle starting at $1/2$ has only finitely many zeros, all on its left edge and of finite multiplicity. At 1 the reciprocal has a removable zero. The finite Euler product has modulus bounded by $P_y(\alpha)=e^{O(T/Y)}$. The bound for $R_y$ below holds on the full product strip. These estimates also justify the two shifts together, since the absolute integral of the other line costs at most $e^{2T}$.

For $\Re s,\Re t\ge\alpha$ and $|u|\le2$, $R_y$ is uniformly bounded. Indeed
$$
 \sum_{p>y}p^{-2\alpha}
 = (1+o(1))\int_y^\infty\frac{x^{-2\alpha}}{\log x}\,dx
 = (1+o(1))\int_1^\infty \frac{e^{-(2\alpha-1)Yr}}r\,dr
 \ \longrightarrow\ J. \tag{4}
$$
Partial summation is uniform because the relative prime-count error above $y$ tends to zero, the endpoint term is $O(1/Y)$ and the integral stays bounded. The denominators in $R_y$ change this sum by $o(1)$ at $(\alpha,\alpha)$, and $\sum_{p>y}p^{-4\alpha}=o(1)$. Thus $R_y(\alpha,\alpha;u)=e^{-uJ}+o(1)$ uniformly. The sum $\sum_{p>y}(\log p)p^{-2\alpha}$ is $O(Y)$ by the same calculation, so both first partial derivatives of the product on the strip are $O(Y)$ by termwise estimation.

On $s=\alpha+i\tau$,
$$
 \Phi(\alpha)-\Re\Phi(s)\ge
 \nu T\tau^2/2+\sum_{p\le y} p^{-\alpha}(1-\cos(\tau\log p)).
$$
For $|\tau|\le1/Y$ the prime term is $\gg V\tau^2$ by (2). For $1/Y<|\tau|\le10^6$ the first term alone saves $\exp(-\nu T/(2Y^2))$ in the integral. The reciprocal is bounded near the real point $1/2$, and the polynomial loss away from it is absorbed by that saving. Hence up to $o(e^{\Phi(\alpha)}/\sqrt V)$ in absolute integral norm, only $|\tau|\le Y/\sqrt V$ matters. Throughout this central interval,
$$
 \Phi(\alpha+i\tau)=\Phi(\alpha)-V\tau^2/2
                +O(TY^2|\tau|^3)
                =\Phi(\alpha)-V\tau^2/2+o(1).
$$
This follows by the absolute third derivative bound from (2). On the product of the two central intervals $R_y=e^{-uJ}+o(1)$ since $Y^2/\sqrt V\to0$. Performing the ordinary real Gaussian integrals gives
$$
 A=\frac{e^{\Phi(\alpha)}}{\zeta(\alpha)\sqrt{2\pi V}}(1+o(1)),\quad
 C(u)=\frac{e^{2\Phi(\alpha)}}{\zeta(\alpha)^2\,2\pi V}
                       \big(e^{-uJ}+o(1)\big).
$$
Since $\zeta(\alpha)$ is negative and bounded away from zero as $\alpha\to1/2$ on the real axis, (1) follows.

## 4. A lower bound on the original unweighted negative cell energy

Write $E_{-,1}$ for the negative energy on the actual grid of *Divisibility* (1). The test $w$ is nonnegative, with uniformly bounded shell-scaled supremum and Lipschitz norm. The cell-minimum argument of *Divisibility* (6) at $q=1$ gives the explicit estimate
$$
 -A\ll T^2 2^{s_Z/2}(1+\sqrt{E_{-,1}}),\qquad
 s_Z=\lceil\sqrt{\lfloor\log_2 Z\rfloor}\rceil.
$$
Indeed the summed squared dual norm per shell is $O(2^{s_Z}+T2^{-s_Z})$ and the final absolute residual is bounded per shell. Since $\sqrt T+\log T=o(T/Y)$, we obtain
$$
 \boxed{\quad E_{-,1}\ \ge\ \exp((2B-o(1))T/Y).\quad} \tag{5}
$$
The same conclusion holds for the one-sided matching cost on the right of *Gaussian* (10) with exponent $B$ in place of $2B$, by pairing the positive weight here directly. No theta anchor or opposite-polarity transfer is needed for this negative sign.

The estimate refutes any polylogarithmic or $\exp(O(\sqrt{\log Z}))$ upper on that energy. It does not refute $Z^\epsilon$ for every $\epsilon>0$. The distinction is essential because the real stationary point approaches the line at distance of order $1/\log\log Z$. No claim about the infinite-height zero set follows from the real saddle alone.


## 5. Removing the finite zero verification from the energy bound

The same lower bound (5) follows without checking a single zeta zero numerically. The argument changes the auxiliary weight within a bounded set of translates. It leaves the original cells, labels and roughness threshold fixed. The resulting filtered weight also gives exactly the constants $B,J$ in (1). For the particular **unshifted** weight in §1 we retain the cited finite verification.

Take all distinct sites $\rho=1/2+\delta+i\gamma$ with $\delta>0$ and $0<\gamma\le 10^6$. This set is finite by meromorphicity. There are no real zeros in $(1/2,1)$, as follows from the real integral formula for zeta in *Gaussian* §2. For each site set $r_\rho=\pi/\gamma$ and let $m_\rho$ be its multiplicity. Form the fixed entire function
$$
 H(s)=\prod_\rho
 \left(\frac{1+e^{-\delta r_\rho}\,e^{(s-1/2)r_\rho}}
            {1+e^{-\delta r_\rho}}\right)^{m_\rho}
 =\sum_\ell b_\ell e^{(s-1/2)t_\ell}.
$$
Here $b_\ell\ge0$, $\sum b_\ell=1$, and $0\le t_\ell\le\sum_\rho m_\rho r_\rho$, a finite bound independent of $Z$. Use $H=1$ for an empty list. Each factor vanishes at its designated site and conjugate. Consequently $H(s)/\zeta(s)$ has no singularity in the finite closed rectangle to the right of $1/2$ apart from possible zeros of zeta on that left edge. On the rectangle beginning at $\alpha$ it is bounded by the same type of $O(Y^M)$ as before, by factoring the finitely many remaining edge poles. This includes the case of sites on the horizontal sides.

In both the single and double integrals replace the reciprocal by $H(s)/\zeta(s)$ in each variable. This is equivalent to replacing the weight by
$$
 \widetilde w(n)=
 \frac{\chi(\log n/T)}{\sqrt{2\pi\nu T n}}
 \sum_\ell b_\ell
 \exp\left(-\frac{(\log n-cT-t_\ell)^2}{2\nu T}\right).
$$
Indeed multiplication by $e^{(s-1/2)t_\ell}$ shifts the center by $t_\ell$ before applying the fixed cap. Since each shift is bounded as $T\to\infty$, the tail exponent $25T$ used in §3 becomes $25T+O(1)$ and the same exponential error is available. The filter is bounded on $1/2\le\Re s\le2$ independently of height. In the central intervals of §3 we have $H(s)=1+o(1)$ uniformly, since $H(1/2)=1$ and $\alpha\to1/2$. Thus the leading real saddle is unchanged. The two-variable factor $R_y$ is identical, and in the double integral the extra factors tend to $1$ in both central intervals. In particular
$$
 \frac{\sum_{m,n}\mu_y(mn)\widetilde w(m)\widetilde w(n)}
      {(\sum_n\mu_y(n)\widetilde w(n))^2}
       \longrightarrow e^{-J}.
$$

The filtered weight is nonnegative, with uniformly bounded shell-scaled supremum and Lipschitz norm, because it is a convex combination of a fixed finite number of translated Gaussians with a common cap. Applying §4 proves (5) with the same $2B$. The set of shifts need never be computed for this existence argument. Convexity also shows that on every sufficiently late horizon at least one of the individual translated weights has a signed sum at most $-\exp((B+o(1))T/Y)$. That last inference concerns the linear sum only. The coprime ratio without finite verification is proved for the full filtered weight.
