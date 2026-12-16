# A fixed positive kernel at all heights

**Result independent of the retained arithmetic and of the verified zero height.** Let $U,B,C$ have the meanings in [Sphere](Sphere.md). There is a single explicit even probability density $p$ so that at every real center $L$
$$
 \int p(u)U(L+u)\,du=0,\qquad
 \int p(u)B(L+u)\,du=C>0. \tag{1}
$$
With $L$ large, cutting off at
$$
 R_L=\tfrac12\log L
$$
and renormalizing incurs only $O(e^{-2L})$ error. For comparison, the sphere estimate is useful up to extremely large finite centers with very small radius but eventually uses radius proportional to $L$. Formula (1) gives **actual successful fourth-power samples at arbitrarily large scales**. The averages can also be modified to expose just one conjugate pair. This will give a local energy theorem and a precise warning about sign cancellation.

## 1. A direct derivation

Let $\xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$ and $\Xi_0(z)=\xi(1/2+z)$. Define
$$
 \Phi(u)=\sum_{m\ge1}
 \left(4\pi^2m^4e^{9u/2}-6\pi m^2e^{5u/2}\right)e^{-\pi m^2 e^{2u}},\qquad
 p(u)=\frac{\Phi(u)}{\Xi_0(0)} .
$$
For $u\ge0$ each term is positive. Write $A(u)=e^{u/2}\sum_{m\ge1}e^{-\pi m^2e^{2u}}$. Jacobi inversion gives $A(u)-A(-u)=(e^{-u/2}-e^{u/2})/2$. Consequently $\Phi=(\partial_u^2-1/4)A$ is even. For $\Re z>1/2$, integration by parts twice and the integral for the gamma function yield
$$
 \int_{\mathbb R}e^{zu}\Phi(u)\,du
 =\tfrac12(z^2-1/4)\pi^{-(z+1/2)/2}\Gamma((z+1/2)/2)\zeta(z+1/2)
 =\Xi_0(z).
$$
The boundary terms vanish by the two tail formulas for $A$. The left side is entire since $\Phi(u)\asymp\exp(9|u|/2-\pi e^{2|u|})$ for $|u|\ge1$, by comparison with its first term. Thus $p$ is a strictly positive probability density and its bilateral transform $P(z)$ vanishes at **all** the sites $w$, with multiplicity. Also $C=(\log\Xi_0)''(0)=\int u^2p(u)\,du>0$.

The absolutely summable coefficients of the two series, bounded real parts and integrability of $e^{|u|/2}p(u)$ justify (1). For $L\ge e^2$ the omitted mass times the envelope of either function is
$$
 \ll e^{L/2}\int_{R_L}^{\infty}\exp(5u-\pi e^{2u})\,du
 \ll L^{3/2}e^{-(\pi-1/2)L}.
$$
This proves the claimed error, including the normalization. These calculations are for the completed spectral object and include the pole contribution in $B$.

## 2. A successful sample in every late block

The previous [fourth-power test](../../linkup/Quarter.md) uses
$$
 P_*(t)=\sum_{m\le e^t}\frac{\Lambda(m)}{\sqrt m}(t-\log m),
 \quad t_j=4\log j,\quad
 k=\tfrac12(\gamma_E+\log(8\pi))+\pi/4.
$$
Since $U$ is continuous, there is some $v$ within $R_L$ of $L$ with $|U(v)|\ll e^{-2L}$. Independently there is $t$ in the same interval with $B(t)\ge C/2$. By the hinge formula,
$$
 4e^{t/2}-P_*(t)=B(t)+4+kt-\sum_{m\ge1}
       \frac{1-e^{-(2m+1/2)t}}{(2m+1/2)^2}
 \ge C/2+3+kt .
$$
$P_*$ is convex. On $[t_j,t_{j+1}]$ the chord of $4e^{t/2}$ exceeds this function by at most $(t_{j+1}-t_j)^2(j+1)^2/8\le8$. Therefore one of the two endpoints, indexed by $l$, satisfies
$$
 4l^2-P_*(4\log l)\ge C/2-5+k(L-R_L).
$$
In particular for **every** large integer $N$, take $L=4\log N+\tfrac12\log(8\log N)$. Then $L\le8\log N$ eventually, so
$$
 N\le l\le\left\lceil N(8\log N)^{1/4}\right\rceil,\qquad
 4l^2-P_*(4\log l)\ge4k\log N-5 . \tag{2}
$$
This gives at least one successful sample throughout an unbounded sequence of intervals, with the displayed slack. The original upper requires *every* sample across a block. The quantifiers cannot be interchanged.

## 3. Delete a single pair and retain positive test densities

Select any nontrivial site $w=\delta+i\gamma$, $\gamma>0$, of multiplicity $m$. Let
$$
 D(z)=(z-w)^m(z-\bar w)^m,\qquad Q_*(z)=P(z)/D(z).
$$
The quotient is the transform of a real function $q$ with $|q(u)|\le C_w p(u)$. Here is an explicit construction. If $f$ currently has transform zero at $w$ and $|f|\le A p$, form
$$
 f_1(u) = e^{-wu}\int_u^\infty e^{wv} f(v)\,dv
 = -e^{-wu}\int_{-\infty}^u e^{wv}f(v)\,dv .
$$
Use the first integral at $+\infty$ and the second at $-\infty$. The two-sided estimate for $p$ bounds $|f_1(u)|/p(u)$ by $O_{w,A}(e^{-2|u|})$ on the tails. On compact sets use continuity and positivity. Since $-f_1'-wf_1=f$, the new transform is the old one divided by $z-w$. Repeat $m$ times at each site of the pair. Reality follows by conjugation symmetry and uniqueness of the Fourier transform. Also $Q_*(w)\ne0$.

Subtract its mean by taking $q_0=q-Q_*(0)p$. For sufficiently small fixed $\epsilon>0$, $p_\pm=p\pm\epsilon q_0$ are probability densities between $p/2$ and $3p/2$. For either $V=U$ or $V=B-C$, write $c_w$ for the coefficient $m/(1/4-w^2)$ or $m/w^2$ respectively. Then
$$
 \int p_\pm(u)V(L+u)du
 =\pm2\epsilon\Re\{c_wQ_*(w)e^{wL}\}. \tag{3}
$$
The same tail estimate as in §1 applies. The selected pair need not be simple or rightmost. This construction is only used to prove the lower bound. The observed energy involves no choice of zero.

## 4. Each sign on both profiles

Let $I_T=[T-\tfrac12\log(2T),T+\tfrac12\log(2T)+1]$ for $T$ large. In (3) the center can always be chosen in $[T,T+1]$ to give an absolute cosine bounded below. For instance the sphere chapter gives $\gamma>4$, so there is a phase with absolute cosine one in that interval. Both cutoff intervals fit inside $I_T$. The densities are bounded and nonnegative. It follows for either sign $\nu=\pm1$ and either profile that
$$
 \int_{I_T}[\nu V(u)]_+^d\,du\gg_{w,d} e^{d\delta T}\quad(d=1,2,\ \delta\ge0).
$$
For the square use Jensen on the probability law or Cauchy–Schwarz. In particular with any fixed site in the right closed half of the centered strip, the positive and negative parts cannot both be inferred from the zero average. The elementary correction in $U(t)-e^{-t/2}G(e^t)=O(e^{-t/2})$ does not affect the same lower proof. Taking the supremum of $\delta$ in the lower bound and using the direct upper $|V(u)|\ll e^{\Delta u}$ gives the ordinary limit
$$
 \boxed{\lim_{T\to\infty}\frac1T\log\int_{I_T}[\nu V(u)]_+^d\,du=d\Delta.} \tag{4}
$$
For the uncentered negative part $[-B]_+$ the same assertion holds with $\log(1+\int)$, since a fixed constant does not affect positive exponential growth. The formula for the normalized ramp translates back to the original energies by $dx/x=dt$ and $x=e^t$. It applies to both signs on intervals of multiplicative ratio $2eT$ at log height $T$. For the full long windows one can also obtain a linear lower bound in their log length at $\Delta=0$. Integrate the positive choice in (3) over every center $L$ of the long window at distance at least $\tfrac12\log(2T)$ from its endpoints, with the fixed line pair and sign chosen to give the absolute cosine. The input after clipping is bounded above by twice $p$ for all such centers. Fubini bounds the result by twice the desired energy, and the integral of the absolute cosine or its square grows linearly.

## 5. A restriction on faster universal annihilation

Suppose a probability law has $\Pr(|Y|\ge u)\le C_0\exp(-c e^{\alpha u})$ for all large $u$ and its transform $A$ annihilates all nontrivial zeta sites **with their multiplicities**. Then $\alpha\le2$. Indeed integration of the tail followed by a gamma integral gives
$$
 \log|A(z)|\le (s/\alpha)\log(2+s)+O(1+s),\qquad s=|\Re z|.
$$
By Jensen's formula on the circle of radius $R$, the mean log modulus is at most $2R\log R/(\pi\alpha)+O(R)$, since the mean of $|\cos|$ is $2/\pi$. The Riemann–von Mangoldt count for both signs gives at least $(R/\pi)\log R+O(R)$ for the integrated zero count in this disk, unchanged at leading order by the bounded real parts. As $A(0)=1$, Jensen yields the result. In particular no fixed compactly supported probability can have that entire divisor. This is a restriction on exact annihilation with multiplicities. It does not assert optimality among approximate varying filters or filters that need only distinct zeros.

The fixed theta law has the fastest double-exponential tail parameter in that class. Its exact annihilation explains why (1) is compatible with (4) even if an off-line quartet existed. It supplies no subexponential upper for either nonnegative integral.

## 6. One success versus all successes on the very same block

Put $Y=4\log N$ and $\mathcal J_N=[N,\lceil N(2Y)^{1/4}\rceil]\cap\mathbb Z$. Section 2 proves a strict success in $\mathcal J_N$ for every sufficiently large $N$. An **all-sample** upper $P_*(4\log l)\le4l^2$ on $\mathcal J_N$ for arbitrarily large $N$ is equivalent to RH. In fact, with $d_l=[P_*(4\log l)-4l^2]_+$,
$$
 \lim_{N\to\infty}
 \frac{\log(1+\sum_{l\in\mathcal J_N} d_l^2/l)}{\log N}=8\Delta. \tag{5}
$$
Under RH the left side vanishes since $B\ge0$. If $\Delta>0$, the direct bound $d_l\ll e^{4\Delta\log l}$ gives the upper limit. For the reverse fix $w$ with $\delta>0$ in §3. Use centers inside $[Y,Y+\log(2Y)]$ at distance at least $r=\tfrac12\log(Y/2)$ from either end. Their available length is $\log 4>\pi/\gamma$, so (3) attains the full negative amplitude for $V=B-C$ at some such center. Clipping there costs $O(Y^{O(1)}e^{(1-\pi)Y/2})$, which goes to zero. The constant $C$ is negligible relative to that amplitude. By the same density bound and Jensen as in §4, the integral of $[-B]_+^2$ on this interval is $\gg_w e^{2\delta Y}$.

On each covering knot cell $[4\log l,4\log(l+1)]$ the chord bound of §2 gives $[-B(v)]_+\le d_l+d_{l+1}+12+kv$. Each cell has length at most $4/l$. The upper endpoint ceiling includes the last knot. The integral is therefore $O(Y^2\log Y+\sum_{l\in\mathcal J_N}d_l^2/l)$. Taking the supremum of $8\delta$ proves (5). In particular small positive-part energy on arbitrarily late blocks, even a different sequence of blocks for each exponent loss, suffices.

This result isolates the distinction. An exact theta integral already proves the existence of good samples on every such block. Controlling the failures there requires an upper on their size or their weighted total. The direct full-block comparison to the Möbius field, which pays for both sides of its prescribed interval, is given in [LongField](LongField.md).
