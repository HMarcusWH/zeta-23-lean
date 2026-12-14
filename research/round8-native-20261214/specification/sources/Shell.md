# Two translates in a shrinking interval

**A pole-neutral spectral test with a local prime formula.** This construction avoids the long integration over apertures in the [previous two-vector test](../../research/det2/Cayley.md). At large integer $n$ it sees prime powers only between $\exp(n-o(1))$ and $\exp(n+o(1))$. All the mixed pairings are translates of the same compact function at that $n$. Fewer than $n$ translations suffice eventually. The largest of them has ordinary logarithmic rate exactly the largest horizontal displacement of the zeta zeros, interpreted as a supremum. The only density input is the classical Ingham estimate.

One can prove the lower detection statement without the arithmetic construction. A bound on the tests for arbitrarily late $n$ is still needed for an independent spectral solution.

## 1. Put both vectors in one aperture

Write $W$ for the physical Weil pairing in the normalization of [Packet §§1–3](../../research/det2/Packet.md), $Q(f)=W(f,f)$, and $F_f(w)=\int e^{-wu}f(u)\,du$. Thus
$$
 W(f,h)=\sum_w m_w F_f(w)\overline{F_h(-\bar w)},\qquad
 \Delta=\sup_w\Re w,\qquad w=\rho-\tfrac12.
$$
Here and below sum over distinct nontrivial sites with multiplicity $m_w$. No real site exists. Write $\tau_t f(u)=f(u-t)$. Take an integer $n\ge10$ and set
$$
 a=e^{-\sqrt{\log n}},\quad H=8n/a,\quad h=(10H)^{-1},
 \qquad J=\lfloor n a\rfloor,\quad t_j=n+jh\quad (0\le j\le J).
$$
Use the even probability density $p_n$ obtained by convolving $n$ uniform densities on $[-a/n,a/n]$. To work literally with smooth vectors, convolve once more with the law of the sum of independent uniforms on $[-a2^{-l}/n,a2^{-l}/n]$, $l\ge1$. Include this last law in $p_n$. Its Fourier transform decays faster than any power by using arbitrarily many initial factors, so the resulting density is smooth. Put
$$
 g_n=(\partial_u^2-1/4)p_n,\quad
 K_n=g_n*g_n,\quad Z_n(t)=W(\tau_tg_n,g_n),\quad
 M_n=\max_{0\le j\le J}|Z_n(t_j)|.
$$
Both vectors kill both poles exactly. The common support radius of the unshifted vectors is $r=a(1+1/n)$. Translate both together by $r$ if a left endpoint of zero is desired. The common aperture then ends at $n+Jh+2r$. The diagonal entries are both $Q(g_n)$ by translation invariance. The two-dimensional Gram determinant at each $t_j$ is $Q(g_n)^2-|Z_n(t_j)|^2$.

**Theorem.** On this physical source,
$$
 \boxed{\lim_{n\to\infty}\frac{\log(1+M_n)}{n}=\Delta.} \tag{1}
$$
Under RH all these $2\times2$ matrices are positive semidefinite. Conversely, if for arbitrarily large $n$ each of the $J+1$ determinants is at least $-1$, then RH follows. One can instead require $M_n\le n^{10}$ for arbitrarily large $n$.

## 2. The exact local arithmetic problem

The absolute convergence of the explicit formula for these tests gives
$$
 \begin{aligned}
 P_n(w)&=\left(\frac{\sinh(aw/n)}{aw/n}\right)^n
 \prod_{l\ge1}\frac{\sinh(a2^{-l}w/n)}{a2^{-l}w/n},\\
 Z_n(t)&=\sum_w m_w (w^2-1/4)^2 P_n(w)^2 e^{wt}. \tag{2}
 \end{aligned}
$$
We used negation symmetry. There is also a formula with no zeros. From the central entry $B$ of the sphere chapter one has in distributions for $t>0$
$$
 B''(t)=e^{t/2}-\sum_{m\ge2}\frac{\Lambda(m)}{\sqrt m}\delta_{\log m}(t)
          -\sum_{l\ge1}e^{-(2l+1/2)t}.
$$
This follows by twice differentiating the hinge formula in [Suzuki, (1.1)](https://arxiv.org/pdf/2206.03682#page=1), or the equivalent expansion in [Matrix §4](../../linkup/Matrix.md). Convolve it with $K_n$. Since its transform is $(w^2-1/4)^2P_n(w)^2$, (2) is exactly
$$
 Z_n(t)=-\sum_{|\log m-t|\le2r}
 \frac{\Lambda(m)}{\sqrt m}K_n(t-\log m)
 -\sum_{l\ge1}\int K_n(u)e^{-(2l+1/2)(t-u)}du. \tag{3}
$$
The pole exponential vanishes and $t>2r$ on our grid. The $L^1$ norm of $g_n$ is at most $(n/a)^2+1/4$ by distributing the two derivatives onto two different uniform densities, each giving a signed measure of total variation $n/a$. The second term in (3) is therefore $O(e^{-2n})$ uniformly on the grid. In particular (1) holds for the absolute maximum of the first sum alone. There is no hidden sum over smaller primes. Each interval lies inside $[n-3a,n+3a]$ on the log scale. In the original variable this is a relative width tending to zero. The test allows a very long list of integers within that interval.

## 3. Spectral truncation costs exponentially little

On the entire critical strip the absolute value of each uniform factor of radius $l$ is at most $e^{l/2}\min(1,1/(l|\Im w|))$. This follows by integration and by the two exponentials. With $\gamma=\Im w$, the absolute value of the coefficient at $w$ in (2) is at most
$$
 C m_w(1+|\gamma|)^4\min(1,n/(a|\gamma|))^{2n}.
$$
The total absolute mass to height $H$ is $O(H^5\log H)$ by the classical zero count. On the bands $2^kH<|\gamma|\le2^{k+1}H$ the tail at our times is at most
$$
 C e^{(n+1)/2}\sum_{k\ge0}(2^kH)^5\log(2^{k+1}H)(8\cdot2^k)^{-2n}
 =O(e^{-3n}).
$$
This gives $|Q(g_n)|=O(H^5\log H)$ by the same calculation at zero and the claimed upper rate. For every fixed $w$, $P_n(w)\to1$, by the locally uniform expansion $\sinh z/z=1+O(|z|^2)$ and the sum of squared radii. Thus the coefficient at a fixed target converges to $m_w(w^2-1/4)^2\ne0$.

## 4. A polynomial on the shrinking grid

Fix a target site $w_*$ with $\sigma_*=\Re w_*>0$ and choose $0<b<\sigma_*$. At height $H$ let $S_n$ contain all distinct sites of real part above $b$ except $w_*$. Include its conjugate if present. By [Ingham's classical zero density bound as stated on p. 1 here](https://arxiv.org/pdf/2507.15184#page=1),
$$
 d=|S_n|\ll_b H^{\alpha_b}\log^5 H,\qquad
 \alpha_b=\frac{3(1/2-b)}{3/2-b}<1 .
$$
Consequently $d\le J$ eventually and $d\log H=o(n)$. No explicit constants from the preprint are needed. Form the polynomial
$$
 A(z)=\prod_{w\in S_n}\frac{z-e^{hw}}{e^{hw_*}-e^{hw}}=\sum_{j=0}^d A_j z^j.
$$
For all large $n$, $|\Im(h(w_*-w))|\le1/5$ and $|\Re(h(w_*-w))|\le1$. On this compact rectangle $(e^z-1)/z$ has modulus bounded below by a strictly positive constant. Local finiteness gives a positive distance from the *fixed* target to all other sites. Therefore the denominator of each factor has modulus $\gg_* h$. No separation between two discarded sites is needed. By the coefficient norm of a product,
$$
 \sum_{j=0}^d |A_j|\le(C_*H)^d=e^{o(n)}.
$$
It follows from (2) that
$$
 \sum_{j=0}^d A_jZ_n(t_j)
 =m_{w_*}(w_*^2-1/4)^2P_n(w_*)^2 e^{nw_*}
 + O(e^{bn+o(n)}).
$$
The discarded height tail retains the exponentially small bound after the coefficient loss. All terms below the real cutoff cost at most $e^{b(n+1)}$ times their polynomial coefficient mass and the same loss. Taking moduli yields $\liminf n^{-1}\log(1+M_n)\ge\sigma_*$. Take the supremum. If no such target exists the upper bound alone gives (1). The positive semidefinite direction is immediate from the Gram representation on the line. In the opposite direction the determinant allowance gives $M_n\le\sqrt{1+Q(g_n)^2}$ on the specified subsequence.

The polynomial is a proof device. Its coefficients, the threshold $b$ and even the presence of the target are absent from the tests. In particular it would be circular to assume small values of (3) because only a sublinear number of right sites can survive. One such site already forces exponential growth.

## 5. A quantitative exclusion from fewer translates

Keep $a,h,H$ but replace $J$ by $\lfloor n^\theta\rfloor$ with $0<\theta<1$. A cofinal upper $M_n\le e^{o(n)}$ then excludes every site with
$$
 \Re w>\frac{3(1-\theta)}{2(3-\theta)}.
$$
Indeed, just below the real part of any such target choose $b$ with $\alpha_b<\theta$. The same interpolation works. This describes a fixed saving if the sample budget is restricted, without making a claim that the requisite upper has been proved by the spectral construction.
