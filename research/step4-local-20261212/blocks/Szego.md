# Sharp order of the positive determinant excess

For the ordinary zeta Gram determinants of [Prediction §1](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/local/proofs/Prediction.md#L7-L57), with the same center $a=10$, we prove unconditionally
$$
 \boxed{\quad A_M-D\asymp \sqrt{\frac{\log M}{M}}.\quad} \tag{1}
$$
In particular $\log\Delta_M-2M(\log f_0+D)\asymp\sqrt{M\log M}$ by summation. The lower bound is [the cutoff argument, §7](cutoff.md). This supplement gives the matching upper by an estimate on boundary moduli. It does not determine $D$.

## 1. Reduction to a smooth majorant

Use the notation of [the cutoff argument, §§1–2](cutoff.md). In particular $F=BH$, where $B$ contains the interior zeros and $H$ is outer. For $r>0$ put
$$
 z(w)=\frac{w-10}{w+10},\qquad
 u(r,t)=\log|H(z(r+it))|,\qquad
 f(t)=u(0,t)=\log|\zeta(1/2+it)|.
$$
The boundary coordinate is $z(it)$, with normalized measure $dm=10\,dt/(\pi(100+t^2))$. We write $W=e^{2f}$, $\mu=\int f\,dm=\log f_0+D$. Let $T_M(V)$ be the Gram matrix of $1,z,\ldots,z^{M-1}$ in weight $V$ and $\Delta_M(V)=\det T_M(V)$, so $\Delta_M=\Delta_M(W)$. For circle functions use
$$
 {\cal S}(g)^2=\sum_{n\ge1}n|\widehat g(n)|^2 .
$$
For each bounded real $g$ of finite energy,
$$
 \log\Delta_M(e^{2g})\le 2M\int g\,dm+4{\cal S}(g)^2. \tag{2}
$$
Indeed, the normalized determinants on exponentiating the left side minus the mean term increase to the exponential of the energy term by the strong Szegő theorem in [Simon, Theorem 1.1](https://arxiv.org/pdf/math/0402110#page=3). Monotonicity follows directly because successive determinant ratios are the minimum weighted squared norms of monic polynomials of the corresponding degrees. Jensen bounds each norm below by $\exp(2\int g\,dm)$. This gives (2) for each $M$ even when we choose a different $g$ for each size.

Take
$$
 \ell=\log M,\qquad d=1/\ell,\qquad Y=\sqrt{M/\ell}.
$$
We will construct a bounded real $g$ with
$$
 \int (g-f)\,dm\ll 1/Y,\qquad
 {\cal S}(g)^2\ll Y\ell,\qquad
 \log\Delta_M(W)\le\log\Delta_M(e^{2g})+o(1). \tag{3}
$$
The construction majorizes $f$ up to an extremely remote tail. By the decreasing property of $A_j$ from Prediction,
$$
 2M(A_M-D)\le 2\sum_{j=1}^M(A_j-D)=\log\Delta_M(W)-2M\mu .
$$
Thus (2)–(3) give (1).

## 2. Local moments of the outer logarithm

On a height band $t\asymp X$, write $\|v\|_{p,X}=(X^{-1}\int|v(t)|^p\,dt)^{1/p}$, with integration over the band in use. All the estimates below hold for any fixed positive lower and upper multiples of $X$, including fixed enlargements. Negative heights follow by symmetry. A single bounded central interval may be used for $X=1$. Write $L=\log(2+X)$.

For $0<r\le2$ we claim
$$
 \begin{aligned}
 \|u(2,\cdot)\|_{8,X}&\ll1,\\
 \|\nabla u(r,\cdot)\|_{8,X}
    &\ll \frac{\log(2+rL)}r &&(r\ge 1/L),\\
 \|\nabla u(r,\cdot)\|_{2,X}
    &\ll \sqrt{L/r} &&(r\le 1/L),\\
 \|u_r(r,\cdot)\|_{1,X}&\ll L,\qquad
 u_r(r,t)\ge -C L .
 \end{aligned} \tag{4}
$$
All implicit constants are absolute for the finitely many band enlargements used below. In particular
$$
 0\le u(r,t)+CrL-f(t),\qquad
 \|u(r,\cdot)+CrL-f\|_{1,X}\ll rL . \tag{5}
$$
Here and below the inequality is understood also at boundary zeros, with the integral statements taken almost everywhere. Equation (5) follows by integrating the last line of (4) and using the continuous boundary limit away from zeros.

We give details of (4) to make explicit how off-line zeros enter. For large $X$, count all ordinates $\gamma=\Im\rho$ with multiplicities and put $\delta_\rho=|\Re\rho-1/2|$. With $P_y(x)=y/(y^2+x^2)$, the reflected xi product in [cutoff (3)](cutoff.md) gives
$$
 u_r(r,t)=-\tfrac12\log(t/(2\pi))
              +\sum_\rho P_{r+\delta_\rho}(t-\gamma)+O(1) ,
 \qquad 0<r\le3 . \tag{6}
$$
This uses the real logarithmic derivative of $2\pi^{s/2}/(s^2\Gamma(s/2))$ at $s=1/2+r+it$, by Stirling's formula in a fixed strip. Local differentiation is justified by the paired product. Zeros beyond a fixed enlargement of the band contribute $O(L/X)$ by the unit-interval zero bound. Each remaining kernel has integral $\pi$ and there are $O(XL)$ such zeros. This proves the last line of (4).

### Counting estimates

The inputs are the Riemann–von Mangoldt estimate, Fujii's increment bound, and the Selberg density estimate, in [Maples and Rodgers, Theorems 1.1, 2.2, 2.4 and (5)–(6)](https://arxiv.org/pdf/1404.3080#page=4). We only use upper bounds. For $0<v\le1$ and $p=8,16$ these give
$$
 \left\|N(t+v)-N(t)-\frac v{2\pi}\log\frac t{2\pi}\right\|_{p,X}
 \ll \log(2+v L). \tag{7}
$$
Indeed apply Theorem 2.2 on a fixed number of dyadic intervals with length equal to the lower endpoint, and use (5)–(6) there for the smooth term. Also, by [Theorem 2.4](https://arxiv.org/pdf/1404.3080#page=5) and reflection, the number of zeros on any fixed enlarged band with $\delta_\rho\ge j/L$ is $O(XL e^{-cj})$ for integers $j\ge0$ and some $c>0$. For $j=0$ use the total count and for $j>0$ one may apply the strict version at $j/(2L)$.

Partition a fixed enlarged band into grid cells of length $a=1/L$, allowing end cells to extend to full length. In cell $i$ let $n_i$ count ordinates and $w_i$ be the sum of their $\delta_\rho$. Extend these sequences by zero. Then
$$
 \sum_i n_i^{16}\ll XL,\qquad
 \sum_i w_i^8\ll XL\,a^8 . \tag{8}
$$
For the first bound average the count in windows $[t,t+2a]$ over all $t$ in the preceding cell and apply (7). For the second split into $j\le L\delta_\rho<j+1$. The counts of this part have normalized $\ell^1$ norm $O(e^{-cj})$ and normalized $\ell^{16}$ norm $O(1)$ for counting measure divided by $XL$. Interpolation gives normalized $\ell^8$ norm $O(e^{-c'j})$ with $c'>0$. Multiply by $(j+1)a$ and sum. In particular (8) holds with any smaller positive moment at the corresponding scaling.

### The horizontal derivative for $r\ge a/2$

Replacing all kernels in (6) by $P_r$ costs $O(1/r)$ in the normalized eighth norm. Indeed
$$
 |P_{r+\delta}(x)-P_r(x)|\le \frac{\delta}{r^2+x^2}.
$$
For $t$ in cell $i$ the near-band error is bounded by a constant times $\sum_m w_{i+m}/(r^2+m^2a^2)$. The nearest cells are covered since $r\ge a/2$. By (8) and the triangle inequality the normalized eighth norm is
$$
 \ll a\sum_m(r^2+m^2a^2)^{-1}\ll 1/r .
$$
The remote zeros cost $O(L/X)$ as before.

Write $C(t,y)$ for the number of all ordinates in $(t-y,t+y)$ including negative ordinates when necessary. Then
$$
 \sum_\rho P_r(t-\gamma)-\tfrac12\log(t/(2\pi))
 =\int_0^\infty (-P_r'(y))
       \left(C(t,y)-\frac y\pi\log\frac t{2\pi}\right)\,dy .
$$
For $0<y\le1/2$, the normalized eighth norm of the parentheses is $O(\log(2+yL))$ by (7). For $1/2<y\le L$ split into intervals of length at most one to obtain $O(y\log(2+L))$, since the smooth logarithm varies by $O(y/X)$ there. For $y>L$ the unit-interval count gives $O(y\log(2+X+y))$ pointwise. Using $-P_r'(y)=2ry/(r^2+y^2)^2$, the three contributions are
$$
 \ll \frac{\log(2+rL)}r,\qquad
 \ll r\log(2+L),\qquad
 \ll r
$$
respectively. The first estimate follows by scaling $y$ by $r$. For $r\le3$ the first bound absorbs the others. This proves the horizontal large-$r$ estimate, including the range $a/2\le r<a$.

### The horizontal derivative for $r\le a$

For $t$ in cell $i$, the kernels from cells $i-1,i,i+1$ have summed squared integral on that cell at most
$$
 \frac{\pi}{2r}(n_{i-1}+n_i+n_{i+1})^2
$$
by the $L^2(\mathbb R)$ norm of $P_y$. Summing gives normalized second norm $O(\sqrt{L/r})$ by (8). For the other cells in the enlarged band bound the sum by
$$
 C\sum_{|m|\ge2}\frac{a n_{i+m}+w_{i+m}}{m^2a^2}.
$$
Its normalized second norm is $O(1/a)$, also sufficient. This proves the small-$r$ estimate for $u_r$.

### The tangential derivative

At $r=2$, the Euler product bounds $\log |F|$ and its first derivatives in $(r,t)$ uniformly. The absolute value of the log modulus of each right-site Blaschke factor and its first derivatives are bounded by $C\delta_\rho/(1+(t-\gamma)^2)$ there, by the explicit ratio of the two distances at horizontal offsets $2\pm\delta_\rho$. The same convolution estimate as after (8), now at fixed scale one, gives
$$
 \|u(2,\cdot)\|_{8,X}+\|u_t(2,\cdot)\|_{8,X}\ll1 .
$$
The function $u_r$ is harmonic. An interior gradient estimate on disks of radius $s/4$ at $(s,t)$, followed by the integral triangle inequality in $t$, gives
$$
 \|\partial_t u_r(s,\cdot)\|_{p,X}
 \ll s^{-1}\sup_{3s/4\le v\le5s/4}\|u_r(v,\cdot)\|_{p,X}
$$
with a slightly enlarged band on the right. For example, differentiate a smooth radial average supported on that disk. Integrate in $s$ from $r$ to $2$. For $r\ge a$ the eighth-norm bound follows from $\int_r^2\log(2+sL)s^{-2}ds\ll\log(2+rL)/r$. For $r<a$ the additional second-norm cost is at most $O(\int_r^a\sqrt{L/s}\,ds/s)\ll\sqrt{L/r}$, using either bound at comparable scales around $a$.

On bounded bands the same estimates with bounded $L$ follow directly by removing the finitely many boundary zeros locally from $H$. Each logarithmic singularity has gradient of size $O((r^2+(t-\gamma)^2)^{-1/2})$, and its horizontal derivative is a positive Poisson kernel. This completes (4).

## 3. Estimating the circle energy on a band

Use dyadic bands $X=1,2,4,\dots$ up to $X\le 2\sqrt M\,\ell^2$. Then $L\le \ell$ eventually. We will apply (4) as follows with $b(r)=\log(2+r\ell)$:
$$
 \begin{aligned}
 \|\nabla u(r,\cdot)\|_{2,X}&\ll\sqrt{\ell/r} &&(0<r\le d),\\
 \|\nabla u(r,\cdot)\|_{2,X}&\ll b(r)/r &&(d\le r\le2).
 \end{aligned} \tag{9}
$$
In the second line the intermediate range $d\le r\le 1/L$ uses $\sqrt{L/r}\le1/r$. For $X\ge Y$ the second line holds also in eighth norm, since $L\ge\ell/3$ eventually. Indeed, the large-$r$ proof of (4) extends to $r\ge a/4$. In the horizontal estimate allow $r\ge a/8$ in the cell kernel comparison, changing the absolute constant, and then apply the same disk argument.

Let $\chi_X$ be smooth, bounded by one, supported where $X/2\le |t|\le2X$ and with $|\chi_X'|\ll1/X$. For $X=1$ include the origin. For any locally Lipschitz $V(t)$ one has
$$
 {\cal S}(\chi_X V)^2\ll
 X\|V\|_{2,X}\big(\|V'\|_{2,X}+X^{-1}\|V\|_{2,X}\big). \tag{10}
$$
Indeed, $\sum_n|n||\widehat v(n)|^2\le \|v\|_{L^2(dm)}\|\partial_\theta v\|_{L^2(dm)}$ by Parseval. The measure on the band is comparable to $dt/X^2$, and the angular derivative costs a factor comparable to $X^2$ times the $t$ derivative.

Write $U_r(t)=u(r,t)$ for a slice, keeping $u_r$ for the derivative. We obtain
$$
 {\cal S}(\chi_X U_h) \ll
 \begin{cases}
  \sqrt{X\ell}\,(1+\log(d/h)),&0<h\le d,\\
  \sqrt{X/h}\,b(h),&d\le h\le2 .
 \end{cases} \tag{11}
$$
Telescope the slice at $h$ up to $2$ by doubling, stopping at $d$ as well if starting below $d$. For $r\le s\le2r$ on the same side of $d$, put $V=U_r-U_s$. By (9), integrating radially for the value and using the two tangential bounds for the derivative,
$$
 \|V\|_{2,X}+r\|V'\|_{2,X}\ll
 \begin{cases}
  \sqrt{r\ell}, & s\le d,\\
  b(r), & r\ge d .
 \end{cases} \tag{12}
$$
Thus the energy seminorm of the localized difference is $O(\sqrt{X\ell})$ below $d$ and $O(\sqrt{X/r}\,b(r))$ above $d$. The latter bounds sum to $O(\sqrt{X/h}\,b(h))$ when starting at $h\ge d$, since $b(2^jh)\le b(h)+j\log2$. The last slice costs $O(\sqrt X)$ by (4) and the fixed-scale derivative estimate at $2$ proved there. This proves (11).

## 4. A majorant on each band

Put $h=X^2/M$, so $h\ell=(X/Y)^2$. When $X<Y$ take
$$
 g_X(t)=u(h,t)+C h\ell .
$$
By (5), (10)–(11) this dominates $f$ on the band and satisfies
$$
 \|g_X-f\|_{1,X}\ll h\ell,\qquad
 {\cal S}(\chi_Xg_X)\ll\sqrt{X\ell}\,(1+\log(d/h)). \tag{13}
$$

For $X\ge Y$ let $v(t)=u(d,t)+C$ with $C$ large enough that $v\ge f$ on the enlarged band by (5). Use the grid $jh$, $j\in\mathbb Z$. Prescribe
$$
 g_X(jh)=\max_{|t-jh|\le h} v(t)
$$
and interpolate linearly. On every cell both endpoint values dominate $v$ throughout the cell. We claim
$$
 \|g_X-f\|_{1,X}\ll (h\ell)^{1/8},\qquad
 {\cal S}(\chi_Xg_X)\ll \sqrt{X/h}\,(h\ell)^{1/8}. \tag{14}
$$
All grid estimates will be on the cells meeting the band. Enlarging each cell by a fixed number of neighbors is harmless because $h/X=X/M=o(1)$ uniformly in our range.

For $I_j=[jh,(j+1)h]$ let $I_j^+$ be the union of $I_j$ with its two immediate neighbors. Define the norm on cell data by
$$
 \|c\|_{8,\mathrm{cells}}^8=(h/X)\sum_j |c_j|^8
$$
over the cells in use. For $r\le h$,
$$
 \left\|\sup_{I_j^+}|V|\right\|_{8,\mathrm{cells}}
 \ll (h/r)^{1/8}\big(\|V\|_{8,X}+r\|V'\|_{8,X}\big). \tag{15}
$$
Subdivide the enlarged cell into intervals of lengths between $r/2$ and $r$. On each, bound the supremum by the mean absolute value plus the integral of the absolute derivative. Raise to the eighth power, apply Hölder, and sum over subintervals, using bounded overlap. The right side uses a fixed enlarged band.

If $d\le h\le2$, take $U=U_h$. Apply (15) to the successive slice differences from $d$ to $h$, whose eighth-norm analogue of (12) follows from (9). We get
$$
 \left\|\sup_{I_j^+}|v-U|\right\|_{8,\mathrm{cells}}
 \ll 1+\sum_{r=2^m d<h,\ m\ge0}(h/r)^{1/8} b(r)
 \ll (h\ell)^{1/8}. \tag{16}
$$
The last step uses $\sum_{m\ge0}2^{-m/8}(1+m)<\infty$. The oscillation of $U$ on $I_j^+$ has cell norm at most $O(h\|U'\|_{8,X})=O(b(h))=O((h\ell)^{1/8})$. If $h>2$ take $U=0$. Telescope to $2$ instead, and use (15) at $r=2$ on the final slice, costing $O(h^{1/8})$. Thus (16) and the oscillation bound hold in both cases.

On $I_j$, the quantity $|g_X-U|$ is bounded by the supremum and oscillation just estimated, since each grid value comes from $I_j^+$. The same bounds up to a factor two control $h|g_X'|$ on that cell, by subtraction of the endpoint values. Hence
$$
 \|g_X-U\|_{2,X}+h\|(g_X-U)'\|_{2,X}\ll (h\ell)^{1/8}.
$$
Also $\|g_X-v\|_{1,X}\ll(h\ell)^{1/8}$ and $\|v-f\|_{1,X}\ll1$ by (5). This gives the first bound of (14). For the second apply (10) to the difference and (11) to $U$ when present, using $b(h)\ll(h\ell)^{1/8}$.

## 5. Summation and the remote tail

Take a smooth even cutoff $\phi$ equal to one on $[-1,1]$, zero outside $[-2,2]$, nonincreasing on $[0,\infty)$. Use $\chi_1=\phi$ and $\chi_X(t)=\phi(t/X)-\phi(2t/X)$ at dyadic $X\ge2$. Stop at the first dyadic $Z\ge\sqrt M\,\ell^2$, and put
$$
 g=\sum_{X\le Z}\chi_Xg_X+(1-\phi(t/Z))\,C_1\ell^2
$$
for a sufficiently large fixed $C_1$. This bounded continuous function is constant near $z=1$. The last term has energy seminorm $O(C_1\ell^2)$ by the circle interpolation inequality used in (10), since it is supported on measure $O(1/Z)$ and has angular derivative $O(C_1 Z\ell^2)$.

We record elementary tail bounds for $R\ge3$.
$$
 \int_{|t|>R}|f|\,dm\ll \frac{\log R}R,\qquad
 \int_{|t|>R} W\,dm\ll \frac{\log R}{\sqrt R}. \tag{17}
$$
The first follows on dyadic bands from (4)–(5) at $r=2$. For the second, on $[X,2X]$ use $K=\lceil X^{3/2}\rceil$. Integrating the floor function from $K$ onwards gives, at $s=1/2+it$,
$$
 \zeta(s)=\sum_{n\le K}n^{-s}+\frac{K^{1-s}}{s-1}
            +O(|s|K^{-1/2}).
$$
The last two terms are $O(X^{1/4})$ together. The polynomial has mean square integral $O((X+K)\log(2K))$ on this band. Indeed the diagonal costs $O(X\log(2K))$ and the remaining terms cost at most a constant times $\sum_{m<n\le K}(\sqrt{mn}\log(n/m))^{-1}\ll K\log(2K)$, splitting at $m=n/2$. Weight by $O(X^{-2})$ and sum.

By (13), (14), (17), and the factor $O(1/X)$ converting normalized band averages to circle integrals,
$$
 \int(g-f)\,dm\ll
 \sum_{X<Y}\frac{(X/Y)^2}X+
 \sum_{Y\le X\le Z}\frac{(X/Y)^{1/4}}X+
 \frac{\ell^2}Z\ll 1/Y .
$$
The triangle inequality for $\mathcal S$ gives
$$
 {\cal S}(g)\ll
 \sum_{X<Y}\sqrt{X\ell}\,(1+2\log(Y/X))
 +\sum_{Y\le X\le Z}\sqrt{M/X}\,(X/Y)^{1/4}
 +\ell^2\ll\sqrt{Y\ell}.
$$
Both sums are dyadic. This proves the first two parts of (3).

Finally, $g\ge-C_0\ell^2$ everywhere for an absolute $C_0$ independent of $C_1$. Indeed the slices used for the grid and the lower bands have $r\ge1/M$ and $|t|\le 4Z$ on their relevant cells, so [cutoff (8)](cutoff.md) gives this bound directly. Choose $C_1>16(C_0+1)$. By the fractional-part formula [Prediction (3)](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/local/proofs/Prediction.md#L69-L78), $f(t)\le\log(2+|t|)+O(1)$. Thus for $R=\exp(C_1\ell^2/2)$ the constant $C_1\ell^2$ also dominates $f$ through $R$. The partition is nonnegative, so $W\le e^{2g}$ through that height.

Set $P=T_M(e^{2g})$, $Q=T_M(W\mathbf1_{|t|>R})$. Then $T_M(W)\le P+Q$ in positive matrix order, and
$$
 \log\Delta_M(W)-\log\det P
 \le \operatorname{tr}(P^{-1}Q)
 \le M e^{2C_0\ell^2}\int_{|t|>R} W\,dm=o(1)
$$
by (17). This uses $\log(1+x)\le x$ on the nonnegative eigenvalues of $P^{-1/2}QP^{-1/2}$. It proves (3) and hence (1).

## 6. Consequence for the common polynomial

For $D=0$, a full-norm minimizing polynomial of degree below $M$ therefore gives total common error at most $1/2$ at $M=\lceil C k^2\log(2+k)\rceil$ for all large $k$ with a sufficiently large absolute $C$. This follows from $d_M=1-e^{-2A_M}$ and $J_{k,M}\le k d_M$. In the full norm the same order of degree is necessary by (1). For the truncated norm the lower bound in [cutoff (17)](cutoff.md) remains smaller. If $D>0$, no choice of the degree achieves this truncated common target for all large $k$ by [cutoff (10)](cutoff.md). The sharp rate is a statement about convergence to the limiting excess, and the independent vanishing of that excess is still open.
