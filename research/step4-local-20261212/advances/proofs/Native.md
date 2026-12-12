# A coprime long-shift test on the actual rough Möbius labels

**S5.P12 · independent paper argument · 12 December 2026**

On one explicitly selected prefix at every horizon, the **entire** contribution from pairs sharing a prime can be removed with relative error tending to zero. A second estimate gives a strict power saving relative to the zeta displacement on any individual band of shifts of power-smaller width, even when the band is far from zero. The resulting signed sum involves only $\mu_y(n(n+h))$ for long shifts $h$ on genuine complete shells. A small upper bound on this remaining sum has not been obtained.

The earlier [pair arithmetic note](../study/PairArithmetic-20261201.md) §2.1 paid for common divisors larger than a fixed power. Its warning about replacing that power by one is important. Here the additional ingredient is a weighted maximum of the **actual** partial sums at the same horizon. The full common-divisor estimate is at this selected location. It is not asserted separately in every cell.

## 1. Statement

Use the [native definitions](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICARound6/PrimeFactorPaths/NativeCells.lean) and let $Z$ be a large integer. Set
$$
 y=\lceil\log_2 Z\rceil^2,\qquad
 \mu_y(n)=\mu(n)\mathbf1_{p\mid n\Rightarrow p>y},\quad
 M_y(t)=\sum_{1\le n\le t}\mu_y(n).
$$
Let $L$ be the least power of two strictly exceeding $Z^{99/100}$ and $D$ the largest power of two at most $Z+1$. The complete shells partition $[L,D)$. Write
$$
 a=\sup_{\zeta(\rho)=0,\ 0<\Re\rho<1}|\Re\rho-1/2|,\quad
 \Delta(b)=\max\left(\frac{4b}{3-2b},\frac{30b-2}{13}\right),\quad d=\Delta(a).
$$
The first branch of $\Delta$ alone works throughout, with the corresponding $d$. In particular $4a/3\le d\le2a$. For $0\le \delta\le1$ define the saving
$$
 g_a(\delta)=\min_{0\le b\le a}\{2(a-b)+\delta\Delta(b)\}.
$$
It is at least $4\delta a/3$ since $\Delta(b)\ge4b/3$. For $\delta\le2/3$ it is exactly $\delta d$ by the 3-Lipschitz bound on $\Delta$. None of these parameters is needed to choose the test.

Take natural logarithms except in $\log_2$. Put
$$
 \eta=(\log y)^{-1/2},\quad \lambda=1/2+\eta,\quad
 R=\max_{1\le x<D,\ x\in\mathbb N}\frac{|M_y(x)|}{x^\lambda}.
$$
Let $r$ be the first maximizing integer and $M=M_y(r)$. Thus $|M|\ge1$. At this horizon and no other roughness cutoff, form
$$
 F_\delta(Z)=2\sum_{r^{1-\delta}<h<r}\
       \sum_{L\le n\le r-h}\mu_y(n(n+h)),\qquad 0<\delta<1.
 \tag{1}
$$
An empty sum is zero. One can fix $\delta=1/8$ throughout. Formula (1) never pairs positions outside the complete shells. It allows different shells for the two positions. This is a new scalar test for the native problem, not an identity asserting that the tree has cross-shell pairs.

**Theorem.** For every fixed $0<\delta<1$,
$$
 \boxed{\lim_{Z\to\infty}
 \frac{\log(1+[F_\delta(Z)]_+/r)}{\log Z}=2a.} \tag{2}
$$
If $a>0$, then $r=Z^{1-o(1)}$, $M^2/r=Z^{2a+o(1)}$ and
$$
 \boxed{\frac{F_\delta(Z)}{M^2}
 =1+O\!\left(\sqrt{\log y}\,e^{-2\sqrt{\log y}}\right)
 +O\!\left(Z^{-1/200+o(1)}\right)+O\!\left(Z^{-g_a(\delta)+o(1)}\right).} \tag{3}
$$
In particular the sum in (1) is then eventually positive. Throughout, $Z^{o(1)}$ in an upper bound permits an arbitrary positive power with its own constant. No rate of approach of any zeros to their supremum is assumed.

Consequently any of the following **unproved** estimates would suffice to force $a=0$.

* For each $\epsilon>0$, at arbitrarily large integer $Z$, $F_{1/8}(Z)\le r Z^\epsilon$.
* At arbitrarily large integer $Z$, $F_{1/8}(Z)\le (1-e^{-\sqrt{\log y}})M^2$.

The first is equivalent to $a=0$ by (2). The second only asks for a relative deficit at the selected prefix, with no particular exponent for its absolute size. We assert sufficiency only for this second test. These claims concern an infinite sequence of horizons.

## 2. Selecting the prefix without a rightmost zero

We give details to separate the selection from the native lower bound [P12 (P2)](../study/continuation/P12.md). The needed upper estimate is
$$
 |M_y(t)|\le Z^{o(1)}t^{1/2+a},\qquad 1\le t\le Z. \tag{4}
$$
It follows by summing the one-cell version of §4 over dyadic shells, or by the supremum-relative bound for ordinary Mertens sums followed by convolution with the $y$-smooth integers. No zero-free half-plane narrower than the one given by the definition of $a$ is used. Thus $1\le R\le Z^{a+o(1)}$.

For a fixed nontrivial zero $\rho$ with $\beta=\Re\rho>1/2$ take a smooth cutoff $\chi$ equal to one on $[0,1/2]$ and zero on $[1,\infty)$. Define
$$
 \Phi(u)=(u\partial_u+1)(u^{-\rho}\chi(u)),\qquad
 W(v)=\sum_{k\ge1}\Phi(kv).
$$
The function $W$ vanishes for $v\ge1$ and has bounded variation on $[0,1]$. For clarity, if $A(s)=\int_0^\infty u^{s-\rho-1}\chi(u)\,du$, integration by parts gives $A(s)=-(s-\rho)^{-1}\int u^{s-\rho}\chi'(u)\,du$. Its only pole is at $\rho$ and it decreases faster than every power on fixed vertical strips at large imaginary part. The Mellin transform of $W$ on $\Re s>1$ is $\zeta(s)(1-s)A(s)$. Both possible poles cancel. Moving the inversion line to $\Re s=-2$ gives $W(v),vW'(v)=O_\rho(v^2)$ at zero, using polynomial growth of zeta in a fixed strip from Euler–Maclaurin. This is the fixed-order test in [S5 §§2–3](../study/continuation/S5.md).

Finite divisor inversion at $D$ gives
$$
 \sum_{n<D}\mu(n)W(n/D)=\Phi(1/D)=(1-\rho)D^\rho .
$$
For $t<D$, ordinary $\mu$ is the convolution of $\mu_y$ with $\mu$ restricted to integers supported on primes at most $y$. Hence
$$
 \Big|\sum_{n\le t}\mu(n)\Big|
 \le R D^\lambda\prod_{p\le y}(1+p^{-\lambda})
 \le R D^\lambda Z^{o(1)} .
$$
For the last bound $\sum_{p\le y}p^{-1/2}\ll\sqrt y/\log y$ follows from the Chebyshev prime bound by partial summation. The product only costs $\exp(o(\log Z))$. Abel summation against $W$ proves $R\ge Z^{\beta-1/2-o(1)}$. First take the lower limit for that fixed zero, then the supremum. By symmetry, $R=Z^{a+o(1)}$ whether or not a rightmost zero exists. If $a>0$, (4) gives $R\le Z^{o(1)}r^a$, forcing $r=Z^{1-o(1)}$. The identity $M^2/r=R^2r^{2\eta}$ gives the stated rate.

## 3. A relative bound for all shared primes

For any interval of integers $I=(b,r]$ with $0\le b<r$ put $S_I=\sum_{n\in I}\mu_y(n)$ and $S_q=\sum_{n\in I,\ q\mid n}\mu_y(n)$. The exact identity
$$
 \sum_{m,n\in I}\mu_y(mn)=\sum_{q\le r}\mu(q)S_q^2 \tag{5}
$$
uses $\mu_y(mn)=\mu_y(m)\mu_y(n)\mathbf1_{(m,n)=1}$. In particular the left side is a signed sum. No independence of prime factors is being assumed.

Only squarefree $q$ supported on primes above $y$ contribute. Write $\mu_{y,q}(n)=\mu_y(n)\mathbf1_{(n,q)=1}$. Its summatory function equals
$$
 \sum_{e:\ p\mid e\Rightarrow p\mid q} M_y(t/e).
$$
Indeed convolution with this smooth indicator cancels the local polynomial $1-p^{-s}$ for every $p\mid q$. For $t\le r$ the absolute value is at most $|M|(t/r)^\lambda\prod_{p\mid q}(1-p^{-\lambda})^{-1}$. This follows also for real $t$ by taking the integer part in the prefix. Applying it at $r/q$ and $b/q$ yields
$$
 |S_q|\le 2 |M| q^{-\lambda}\prod_{p\mid q}(1-p^{-\lambda})^{-1}.
$$
Therefore
$$
 \begin{aligned}
 \sum_{q>1}|\mu(q)| S_q^2
 &\le 4 M^2\left\{\prod_{p>y}
 \left(1+\frac{p^{-2\lambda}}{(1-p^{-\lambda})^2}\right)-1\right\}\\
 &\ll M^2\frac{y^{-2\eta}}{2\eta}
 \ll M^2\sqrt{\log y}\, e^{-2\sqrt{\log y}}. \tag{6}
 \end{aligned}
$$
The estimate follows from $\sum_{n>y}n^{-1-2\eta}\le y^{-2\eta}/(2\eta)$ and $p^{-\lambda}\le y^{-1/2}$. The record exponent tends to $1/2$ slowly enough to make (6) small. Using exactly $1/2$ in this argument would leave a divergent prime sum.

At $a>0$ take $b=L-1$. Eventually $r\ge L$ and $|M_y(b)|/|M|\le (b/r)^\lambda\le Z^{-1/200+o(1)}$. Thus $S_I^2/M^2=1+O(Z^{-1/200+o(1)})$. If instead one wants both positions in the balanced interval $(r/2,r]$, the same argument gives the lower factor $(1-2^{-\lambda})^2$ in place of $1+o(1)$. Both endpoints are inside the complete shells for all sufficiently late horizons when $a>0$.

## 4. Square sums down to singletons, including exclusions

We need an extension of [the earlier contour argument, §§2–3, (6)](../study/continuation/Native.md) in two places. The scale may be much smaller than $Z$ after division by $q$, and the dyadic decomposition must go all the way to unit cells. We give details of both points.

For $1\le q\le Z$ and powers of two $1\le B\le W\le4Z$, partition $[0,W)$ into cells $J$ of length $B$. In each choose an arbitrary subinterval $I_J$, possibly empty, and omit 0. Then, uniformly,
$$
 \boxed{\sum_J\left|\sum_{n\in I_J}\mu_{y,q}(n)\right|^2
 \le Z^{o(1)}\max_{0\le b\le a} W^{1+2b}(B/W)^{\Delta(b)}.} \tag{7}
$$
This includes arbitrary common lower and upper truncations in $[0,W)$. The one-cell case gives (4).

Here are the analytic ingredients and losses. On a shell $[V,2V)$ with $V\ge B$ dyadic, take $G=V/B$. Start with
$$
 A_q(s)=\frac1{\zeta(s)}
 \prod_{p\le y\ \text{or}\ p\mid q}(1-p^{-s})^{-1}.
$$
Each prime occurs once. Throughout $\Re s\ge1/2$ the extra finite product is $Z^{o(1)}$. Besides the Chebyshev bound in §2 one may use $\sum_{p\mid q} p^{-1/2}\ll\sqrt{\log(2q)}$ by ordering the at most $\log_2(2q)$ distinct factors. All these estimates are in terms of **$Z$**, uniformly even for a small $V$.

We use the same zero-density inputs as the earlier note. [Ingham’s bound as stated by Chourasiya and Simonič](https://arxiv.org/abs/2507.15184) gives the first branch of $\Delta$ and [Guth–Maynard](https://annals.math.princeton.edu/2026/203-2/p06) gives the second. For each fixed $0<b<1/2$ and $U\ge2$ they give
$$
 N(1/2+b,U)\ll_{b,\epsilon} U^{1-\Delta(b)+\epsilon}.
$$
At $b=0$ we can just count unit strips. At $b=1/2$ use nonvanishing on the line one. All positive savings below follow already with Ingham's branch.

For a fixed small $\kappa>0$ split the Perron contour at integer heights $m$. Let $b_m$ be the maximum of zero and the real displacements $\Re\rho-1/2$ in $m-4\le\Im\rho\le m+5$, rounded down to a multiple of $\kappa$. Use $\sigma_m=1/2+b_m+2\kappa$ on $[m,m+1]$ and retain the horizontal joins. Each rectangle between that piece and $\Re s=2$ is free of poles of $A_q$. In a dyadic height band $U\le|t|<2U$ there are $O_{\kappa,\epsilon}(U^{1-\Delta(b)+\epsilon})$ pieces in class $b=b_m$, or joins classified by $b=\max(b_m,b_{m-1})$. The range $|t|<2$ costs a constant.

On these pieces $|1/\zeta(s)|\ll_{\kappa,\epsilon}(1+|t|)^\epsilon$. At large heights take the disk centered at $2+it$ of radius $2-\sigma_m+\kappa/2$. This disk has a zero-free neighborhood by construction and excludes the pole. For the analytic Euler logarithm continued from the center, its real part is at most $O(\log(2+|t|))$ by polynomial growth. Its constant term and every fixed Taylor coefficient are bounded independently of $t$ by the Euler series near the center. The real-part bound gives coefficient bounds $O(\log(2+|t|))$ times the inverse radius to the coefficient's order, by integrating the nonnegative difference on the boundary against the appropriate Fourier mode. Divide the Taylor series by $\log(2+|t|)$ and use geometric domination on radius $2-\sigma_m$. The result tends to zero uniformly there for each fixed $\kappa$. The side extending farther left gives the estimate also along joins. At bounded heights compactness suffices.

Enclose each chosen integer interval by endpoints $A,B'$ half a unit outside its first and last integers. Empty intervals contribute zero. Smooth the multiplier of both endpoints by $\exp(u/(16V^2))$ with a fixed smooth probability density supported on $|u|\le1$. This crosses no integer. Exact Mellin inversion gives the kernel $((B')^s-A^s)/s$ times the common smoothing transform, which is $O_N((1+|t|/V^2)^{-N})$ by integration by parts. The reciprocal bound and this decay justify summing the shifted rectangles and dropping the outer horizontal edges.

For completeness, on a vertical class $b$ the squared $L^2(dt)$ norm of the common weight after removing the endpoint kernel is at most
$$
 Z^{o(1)} U^{1-\Delta(b)+O(\epsilon)}(1+U/V^2)^{-2N}.
$$
Here and in taking the sum the factor $Z^{o(1)}$ accounts for the finite Euler product. For $U\le G$, write the kernel as the integral of $x^{s-1}$ in $x$ and use $v=\log(x/V)$. The log intervals are disjoint, of length $O(1/G)$. Cauchy and Plancherel multiply the displayed bound by $O(V^{2\sigma_m}/G)$. For $U>G$, divide by $s$ and sample at each endpoint. Each endpoint type within each parity of the cell index has separation $\gg 1/G$ in $v$. On disjoint neighborhoods of radius $c/U$ about these points the elementary local Sobolev bound for a Fourier synthesis $f$ costs $O(U\int |f|^2+U^{-1}\int |f'|^2)$. Plancherel and the bandwidth give $O(U)$ times the squared Fourier norm. The division by $s$ saves $O(U^{-2})$ after squaring, hence the factor is $O(V^{2\sigma_m}/U)$. For horizontal joins, fix the real coordinate first and use Parseval for the finite trigonometric polynomial at integer frequencies with the appropriate orientations. The same interval and derivative estimates apply in a bounded number of periods. Integrate the resulting vector norms over the bounded real span by Minkowski, using its rightmost abscissa in that class.

The common frequency factor is at most
$$
 U^{1-\Delta(b)}\min(G^{-1},U^{-1})\le G^{-\Delta(b)}.
$$
Sum the square roots of the band estimates and then square. The dyadic losses through $V^2$ and the rapidly decaying tail cost $Z^{O(\epsilon)}$ times logarithms for large fixed $N$. Taking $\kappa,\epsilon$ sufficiently small for each desired loss gives the shell bound
$$
 Z^{o(1)} V\max_{0\le b\le a} V^{2b}G^{-\Delta(b)}. \tag{8}
$$

To obtain (7), the initial cell $[0,B)$ costs $Z^{o(1)} B^{1+2a}$ by summing the one-cell shell bounds. This is allowed by $d\le2a$. The rest consists of shells $B\le V<W$. For every $b$ the exponent $1+2b-\Delta(b)$ is positive, so each shell bound is at most the right hand side of (7). There are at most logarithmically many shells. This proves (7) all the way to singletons. A useful special case is
$$
 B/W\le W^{-\delta}\quad\Longrightarrow\quad
 \sum_J\left|\sum_{n\in I_J}\mu_{y,q}(n)\right|^2
 \le Z^{o(1)}W^{1+2a-g_a(\delta)}. \tag{9}
$$
This avoids assuming that $b=a$ maximizes (8) in the finest cells.

## 5. Sharp shift bands including the long ones

Let $I$ be any integer interval in $[1,r]$. If $\mathcal H$ consists of at most $H$ consecutive integers, $1\le H\le r$, put
$$
 T(I,\mathcal H)=\sum_{m,n\in I,\ m-n\in\mathcal H}\mu_y(mn).
$$
We claim the uniform bound
$$
 |T(I,\mathcal H)|\le
 Z^{o(1)} \max_{0\le b\le a} r^{1+2b}(H/r)^{\Delta(b)}. \tag{10}
$$
In particular this estimate is uniform in the center of the band. It does not bound the sum of absolute values over individual shifts.

First fix $q$ squarefree supported on primes above $y$. In the expansion $\mathbf1_{(m,n)=1}=\sum_{q\mid m,n}\mu(q)$ write $m=qi,n=qj$. The signed factors become $\mu_{y,q}(i)\mu_{y,q}(j)$ since $\mu_y(q)^2=1$. The difference $i-j$ lies in an integer interval of length in number of points at most $H/q+1$. Put $W$ equal to the least power of two strictly larger than $r/q$. Set all weights outside $I/q$ to zero in $[0,W)$.

Partition $[0,W)^2$ by simultaneous dyadic bisection of the two axes. Keep a square as soon as every integer difference in it is allowed. Discard squares with no allowed differences and subdivide the rest through side one. Each kept square of side $B$ has $2B-1$ distinct integer differences, so $B\le H/q+1$. At each fixed side length there are boundedly many kept partners of any given row cell or column cell. In fact unless the root is kept, the parent meets a boundary of the difference interval. For a fixed parent row the lower left differences increase or decrease by $2B$ with consecutive parent columns, while each parent's range of differences has length below $4B$. Hence only a bounded number meet either boundary, and there are two children per axis. This argument works at both ends of a band and includes bands consisting of one shift.

Each kept square contributes a product of two interval charges, clipped to $I/q$. Using $2|uv|\le u^2+v^2$, bounded partner count and (7), summing over the logarithmically many lengths gives
$$
 Z^{o(1)}\max_{0\le b\le a} (r/q)^{1+2b}
 \left(\frac{H+q}{r}\right)^{\Delta(b)}
 \le \frac{Z^{o(1)}}{q}\max_{0\le b\le a} r^{1+2b}(H/r)^{\Delta(b)}.
$$
Here $W\asymp r/q$, $H+q\le2Hq$ and $\Delta(b)\le2b$. Sum over $1\le q\le r$, allowing absolute values after taking the signed rectangle sums. This costs only a logarithm and proves (10). The same proof with $q=1$ alone proves (10) for unrestricted products $\mu_y(m)\mu_y(n)$ before imposing coprimality.

Consequently any $Z^{o(1)}$ bands, each of width at most $r^{1-\delta}$ for fixed $0<\delta<1$, have total signed cost $\le Z^{o(1)}r^{1+2a-g_a(\delta)}$. For up to $Z^\nu$ such bands the bound incurs the factor $Z^\nu$. For a record of scale $r=Z^{1-o(1)}$ and $a>0$, any $\nu<g_a(\delta)$ still gives a strict power saving. Terms can be removed or reweighted by bounded constants on disjoint bands. There is no claim of a saving for an arbitrary union of overlapping bands after counting a shift many times.

## 6. Combining the estimates and locating the remaining gap

Apply (10) to the central band $|m-n|\le\lfloor r^{1-\delta}\rfloor$, using the two halves separately plus the diagonal if needed. The fixed factor in the bandwidth only changes constants. Equations (5)–(6) give, at $a>0$, precisely (3) after dividing by $M^2=r^{1+2a+o(1)}$. This proves (2) when $a>0$. If $a=0$, (10) for each of the two outer bands bounds $|F_\delta|/r$ by $Z^{o(1)}$ irrespective of the selected prefix, proving (2) in that case too.

The result controls actual long intervals of shifts, including the oblique boundaries cutting through leaf rectangles. It still leaves the leading contribution of the full long range. For example fix $\delta=1/8$ and group the remaining positive shifts into blocks of length $\lfloor r^{7/8}\rfloor$. Under $a>0$, (3) and (10) force at least $Z^{d/8-o(1)}$ blocks with positive contribution. A single block anywhere, or a subpower list, cannot account for this. But there are order $r^{1/8}$ blocks, and taking their bounds separately gives the exponent $2a+(1-d)/8$ after division by $r$. This misses a strict improvement even at $a=1/2$.

To compare with the original depth test, [Native (9)–(12)](../study/continuation/Native.md) and [P12 (P2)](../study/continuation/P12.md) show that the full energy for either polarity has logarithmic rate $2a$ while the fixed depth $c$ costs at most $2a-cd$ in exponent. Formula (2) recovers the first rate from a single coprime sum. Controlling all shared factors at the selected location and all short shifts removes two ranges of the arithmetic problem. It does not supply the signed cancellation of the separated coprime products. In particular it gives no independent proof of S5, the native S5.P lower comparison, RH, or C1. No Lean replay is asserted.


## 7. Reproducible finite checks

Run `python3 Native_checks.py` from this directory. The exact integer checks passed for 2,925 band covers, 283,444 pair identities, 140 divisor expansions, 1,239 clipped band sums, 140 sharp cutoffs and 28,416 local exclusion coefficients. The largest observed number of partners per row or column at a fixed depth was three. Another 7,564 rational calculations checked the exponent inequalities on finite grids. These small arrays deliberately vary the roughness cutoff to test repeated factors and missing labels. They do not measure asymptotic parity cancellation or verify the contour estimates.

## 8. A single rectangle inside one complete shell at a prescribed relative width

The test can be confined to two separated intervals inside the **same** shell. The covering may be chosen so that every tested shift is $o(r_*)$ while every such shift exceeds $r_*^{1-\delta}$ for each fixed $\delta>0$ eventually if $a>0$. This uses a new maximizing interval with endpoint $r_*$. It leaves the original prefix $r$ and (1)–(3) unchanged.

### 8.1. A selection rule using only the actual labels

Prescribe $0<w=w_Z<1/2$ with $w\to0$ and $\log(1/w)=o(\log Z)$. One example for large $Z$ is $w=\exp(-\log Z/\log\log Z)$. Keep $D,L,y,\lambda$ from §1. Among all nonempty integer intervals $[A,B]\subseteq[1,D)$ satisfying $A\ge(1-w)B$, maximize
$$
 \frac{|M_y(B)-M_y(A-1)|}{B^\lambda}.
$$
Break ties by smallest $B$, then smallest $A$. Denote the selected interval by $[A_*,r_*]$, its signed sum by $M_*$, and the maximum by $R_*$. Write $s=\operatorname{sgn}M_*$ and $H=\lfloor |M_*|/7\rfloor$. The singleton at one makes $R_*\ge1$.

If $H\ge1$, let $t_0=A_*-1$ and for $1\le j\le7$ take the first index $t_j$ in the selected interval satisfying
$$
 s\big(M_y(t_j)-M_y(A_*-1)\big)=jH .
$$
These are strictly increasing because the increments are $0,\pm1$. Write $I_j=(t_{j-1},t_j]$. Choose the smallest $j\le5$ such that $I_j,I_{j+1},I_{j+2}$ lie in a single complete dyadic shell in $[L,D)$. Use $I=I_j$, $J=I_{j+2}$ and set
$$
 C_w(Z)=\sum_{n\in I,\ m\in J}\mu_y(nm).
$$
If $H=0$ or no such $j$ exists, take $I=J=\varnothing$ and $C_w=0$.

**Theorem.** For any prescribed width as above,
$$
 \lim_{Z\to\infty}\frac{\log(1+[C_w(Z)]_+/r_*)}{\log Z}=2a .
 \tag{11}
$$
Under $a>0$ the selection succeeds eventually, and
$$
 r_*=Z^{1-o(1)},\qquad H=Z^{1/2+a+o(1)},\qquad
 C_w=H^2\left(1+O\!\left(\sqrt{\log y}\,e^{-2\sqrt{\log y}}\right)\right).
 \tag{12}
$$
All shifts are then positive and at most $wr_*$. Their minimum has logarithm $(1-o(1))\log Z$. These are charges of actual integer intervals. They need not be individual leaves of the native tree.

### 8.2. Proof and control of the width

Every initial segment of $[1,D)$ is a union of $O(1+w^{-1}\log D)$ admissible intervals. Starting at the upper endpoint $B$, take $[\lceil(1-w)B\rceil,B]$, leaving a prefix with endpoint strictly below $(1-w)B$. Repeat until empty. Consequently
$$
 R\le O(1+w^{-1}\log D)R_*,\qquad R_*\le2R .
$$
The second inequality uses the two endpoint prefixes. By §2, $R_*=Z^{a+o(1)}$. If $a>0$, (4) gives $R_*\le Z^{o(1)}r_*^a$, hence $r_*=Z^{1-o(1)}$ and the stated size of $H$ follows. The entire selected interval is eventually inside $[L,D)$ and meets at most two complete shells, because $A_*>r_*/2$. At most one of the seven intervals straddles the boundary and the others form at most two runs, each contained in one shell. Some run has length at least three. In fact all admissible triples below work simultaneously.

For a subinterval $U=[u,v]$ of this maximizing interval and an integer $d_0\ge1$, its integer dilation preimage
$$
 U/d_0=[\lceil u/d_0\rceil,\lfloor v/d_0\rfloor]
$$
is empty or admissible, since $\lceil u/d_0\rceil\ge(1-w)\lfloor v/d_0\rfloor$. Thus its charge is bounded in absolute value by $|M_*|d_0^{-\lambda}$. This is the reason no factor $1/w$ enters the relative common-divisor error.

Write $S_q(U)=\sum_{n\in U,\ q\mid n}\mu_y(n)$. For squarefree $q$ with every prime factor above $y$, apply the convolution of §3 on $U/q$ and then the preceding bound at each $d_0=qe$ to get
$$
 |S_q(U)|\le |M_*|q^{-\lambda}\prod_{p\mid q}(1-p^{-\lambda})^{-1}.
$$
Here $e$ ranges over the integers supported on primes dividing $q$. All other $q$ vanish in the divisor sum. The rectangular identity
$$
 C_w=\sum_{q\le r_*}\mu(q)S_q(I)S_q(J)
 \tag{13}
$$
follows by the same inclusion-exclusion as (5). For a successful choice, the $q=1$ contribution is exactly $H^2$. The remaining terms together cost at most the bound in (6) with $M_*$ in place of $M$. Since $|M_*|/H$ is bounded whenever $H\ge1$, this proves (12) and hence (11) at $a>0$. If $a=0$, (4) gives $|M_*|\le Z^{o(1)}\sqrt{r_*}$, and the same absolute bounds in (13) give (11), including the unsuccessful case.

The upper bound on the shifts follows from the width condition. For the lower bound consider any $I_j$ of length $u$. If $u\le Z^{1-\delta}$ along a subsequence for some fixed $\delta>0$, cover it by at most two cells of the least dyadic length $B\ge u$, clipped to $I_j$. Take $W$ the least power of two greater than $Z$ and use (7) for $q=1$. Then
$$
 H^2\le Z^{1+2a-g_a(\delta)+o(1)}
$$
by Cauchy–Schwarz and $B/W\le2Z^{-\delta}$. This contradicts (12) since $g_a(\delta)>0$ when $a>0$. Apply this to the skipped middle interval of the triple. Its full length lies between the two tested positions.

### 8.3. A smaller discrepancy test with a finite comparator

A direct consequence of (12) is that a deficit $C_w\le(1-e^{-\sqrt{\log y}})H^2$ along arbitrarily late successful selections forces $a=0$. One may use the **minimum** of $C_w$ over the admissible triples, or vary the width at each horizon within a prescribed range $w_{\min}(Z)\le w\le w_{\max}(Z)$ with $w_{\max}\to0$ and $\log(1/w_{\min})=o(\log Z)$. All the estimates above are uniform on this range. The selection rule uses no value of $a$.

There is a different test if a much smaller discrepancy is all that can be detected. Fix $0<\theta<1$ and $Q=\lfloor Z^\theta\rfloor$. Form the one-variable comparator
$$
 B_Q=\sum_{q\le Q}\mu(q)S_q(I)S_q(J).
$$
Each factor is a sum on a progression of multiples in just one interval. The comparator includes common-divisor corrections and need not equal $H^2$. For every admissible triple,
$$
 |C_w-B_Q|\le Z^{o(1)}r_*^{1+2a}
                  \sum_{Q<q\le r_*}q^{-1-2a}.
 \tag{14}
$$
Indeed $S_q(U)=\mu(q)\sum_{n\in U/q}\mu_{y,q}(n)$ for the contributing divisors. Use the one-cell case of (7) at the least dyadic length strictly exceeding $r_*/q$ for each factor. Taking absolute values only after these one-dimensional sums proves (14). Thus, under $a>0$,
$$
 \frac{|C_w-B_Q|}{H^2}\le Z^{-2a\theta+o(1)}.
$$
It would suffice to show that for **every** $\epsilon>0$ at arbitrarily late successful selections the ratio is at least $Z^{-\epsilon}$, in either direction. A fixed exponent $\epsilon$ in that lower test would already imply $a\le\epsilon/(2\theta)$. This comparison allows subpower relative discrepancies much smaller than the direct deficit in (12), at the price of changing the reference sum. No such lower bound on the discrepancy is established here. An arbitrary strict deficit from $H^2$ alone could lie within the discarded common-divisor error and is insufficient for this argument.


### 8.4. An adaptive direct test without the comparator

The loss in (12) can also be reduced while retaining $H^2$ itself as the reference. Set $N=\lceil\log Z\rceil$ and use the finite grid
$$
 \mathcal A_Z=\{j/N:1\le j\le\lfloor N/2\rfloor\}.
$$
For each $\alpha\in\mathcal A_Z$ repeat the interval maximization of §8.1 with exponent $1/2+\alpha$, denoting its endpoint by $r_\alpha$. Choose $\widehat\alpha$ maximizing $\alpha\log r_\alpha$, breaking ties by the smaller $\alpha$. Perform the same first-hit selection only on this winning interval. Use $\widehat r,\widehat H,\widehat C_w$ for its endpoint, step and signed rectangle sum. This rule uses no zero data. It can even be implemented with integer comparisons by raising the first quotients to power $2N$ and the second scores in exponential form to power $N$.

**Claim.** Formula (11) holds also for the hatted variables. Under $a>0$ the conclusions about endpoint, steps and shifts persist, $\widehat\alpha\to a$, and
$$
 \left|\frac{\widehat C_w}{\widehat H^2}-1\right|
 \ll \frac{y^{-2\widehat\alpha}}{\widehat\alpha\log y}
 =o(y^{-2\widehat\alpha}).
 \tag{15}
$$
In particular, at arbitrarily late successful selections, **either sign** of discrepancy at least $y^{-2\widehat\alpha}\widehat H^2$ would suffice to force $a=0$. Under positive displacement the relative threshold equals $(\log Z)^{-4a+o(1)}$. This is a smaller required separation than in the direct test of §8.3.

Indeed let $R_\alpha$ be the maximum interval quotient at this exponent. Uniformly on the grid, $1\le R_\alpha\le Z^{o(1)}r_\alpha^{a-\alpha}$ by (4). Accordingly
$$
 \alpha\log r_\alpha\le a\log r_\alpha+o(\log Z).
$$
For each fixed $0<\alpha_0<a$ take grid points converging to $\alpha_0$. Using the maximizing interval for $R_*$ from §8.1 as a competitor gives
$$
 R_\alpha\ge R_*\,r_*^{\eta-\alpha}=Z^{a-\alpha_0+o(1)}.
$$
The uniform upper bound now forces $r_\alpha=Z^{1-o(1)}$ for this sequence. Therefore the lower limit of the winning score divided by $\log Z$ is at least every $\alpha_0<a$. Its upper limit is at most $a$. When $a>0$ the same upper bound forces $\log\widehat r/\log Z\to1$ and then $\widehat\alpha\to a$. The winning charge lies between $\widehat r^{1/2+\widehat\alpha}$ and $Z^{o(1)}\widehat r^{1/2+a}$ in absolute value. This proves the required step size, success and shift assertions as in §8.2.

For (15) the dilation argument is unchanged with the new exponent. The Chebyshev bound on dyadic blocks gives, uniformly for $0<\alpha\le1/2$,
$$
 \sum_{p>y}p^{-1-2\alpha}
 \ll \frac{y^{-2\alpha}}{\log y}
          \sum_{k\ge0}2^{-2k\alpha}
 \ll \frac{y^{-2\alpha}}{\alpha\log y}.
$$
Use this in the Euler product of (6) at the winning exponent, which stays bounded away from zero in its $\alpha$ coordinate if $a>0$. This proves (15) and the rate at positive displacement. For $a=0$ use the one-cell bound in (14) for **all** $q\ge1$ including $q=1$. The sum of $1/q$ costs a logarithm, so $|\widehat C_w|\le Z^{o(1)}\widehat r$ regardless of the winning exponent. This proves the remaining rate assertion. The argument is uniform over the widths and admissible triples specified in §8.3.

The adaptive threshold is a sufficient test. There is still no proof of a discrepancy of this size or of the lower test following (14).
