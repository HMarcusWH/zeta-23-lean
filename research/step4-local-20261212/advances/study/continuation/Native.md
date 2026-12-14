# A power saving at positive depth in the genuine opposed-product tree

**S5.P12 · Round 6 · 12 December 2026**

This paper gives an upper estimate for the actual signed counts. The saving is relative to the zero displacement, and it is strict at every fixed positive fraction of the tree depth if the displacement is positive. It sharpens both the single-path and the summed-cut estimates. It also narrows the source problem to a relative comparison at **one fixed positive depth**. The resulting arithmetic comparison is open. No result here uses the disputed geometric supplier, an RH assertion or a numerical model of the labels.

## 1. Statement

Use [the native definitions at d50f2d213](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICARound6/PrimeFactorPaths/NativeCells.lean) and P12's notation. At integer horizon $Z$ let $y=\lceil\log_2 Z\rceil^2$, $s_Z=\lceil\sqrt{\lfloor\log_2 Z\rfloor}\rceil$, and $\mu_y(n)=\mu(n)\mathbf 1_{p\mid n\Rightarrow p>y}$. A complete shell is $[V,2V)$ with $V=2^j>Z^{.99}$, $2V\le Z+1$. Its level $k$ has $G=2^{s_Z+k}$ aligned half-open cells of width $H=V/G$. Coarse levels satisfy $2k<j-s_Z$. Set $f_J=\sum_{n\in J}\mu_y(n)$ and
$$
 E_\sigma(Z)=\sum_{V,k,J}\frac{[\sigma f_J]_+^2}{V2^k},
 \qquad \sigma\in\{-1,1\}
$$
over these complete coarse levels only. Empty keys can be retained as zero. Let $\Theta=1/2+a$ be the supremum of the real parts of nontrivial zeta zeros, and define
$$
 \Delta(b)=\max\left(\frac{4b}{3-2b},\,\frac{30b-2}{13}\right),
 \quad 0\le b\le1/2,\qquad d=\Delta(a).
$$
Thus $4a/3\le d\le 2a$ and $\Delta$ is increasing and 3-Lipschitz. The second branch improves some constants and may be dropped throughout.

**Theorem 1.** At every coarse depth, uniformly in the shell and with an arbitrary subinterval $I_J\subseteq J$ in each cell,
$$
 \boxed{\sum_J\left|\sum_{n\in I_J}\mu_y(n)\right|^2
       \ll_\epsilon V^{1+2a+\epsilon}G^{-d}.} \tag{1}
$$
For $G\le V^{1/3}$ the additional pointwise estimate is
$$
 \boxed{\max_J\left|\sum_{n\in I_J}\mu_y(n)\right|
       \ll_\epsilon V^{1/2+a+\epsilon}G^{-d}.} \tag{2}
$$
In particular the weighted contribution of level $k$ to either polarity is $\ll_\epsilon V^{2a+\epsilon}2^{-k}G^{-d}$. The corresponding estimate in [TREE_INTERVALS.md, (5)](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/research/RHRC/integration/opica_round6/evidence/step4-prime-transport-2026-11-19/TREE_INTERVALS.md) has only the $2^{-k}$ saving. The argument below replaces a straight Perron line with a union of short zero-free segments, and counts how many segments need each abscissa. It works if $\Theta$ is unattained or equals 1.

## 2. Analytic inputs and variable contour

At height $R\ge2$ the number of zeros with $\Re\rho\ge1/2+b$ and $0<\Im\rho\le R$ is
$$
 N(1/2+b,R)\ll_{b,\nu} R^{1-\Delta(b)+\nu}
 \qquad(\nu>0).
$$
For $0<b<1/2$ use the better of [Ingham's estimate as given by Chourasiya–Simonič](https://arxiv.org/abs/2507.15184) and [Guth–Maynard, Annals of Mathematics 203 (2026)](https://annals.math.princeton.edu/2026/203-2/p06). At $b=0$ the usual total zero count suffices. At $b=1/2$ no zeros occur by nonvanishing at real part one. In fact our later count for the lowest band of abscissae uses just the number of unit intervals.

For $\Re z>1$ the series is
$$
 F(z)=\sum_{n\ge1}\mu_y(n)n^{-z}
     =\frac{1}{\zeta(z)}\prod_{p\le y}(1-p^{-z})^{-1}.
$$
The finite product on $\Re z\ge1/2$ is $V^{o(1)}$ uniformly. Indeed its logarithmic absolute upper is $O(\sqrt y/\log y)$ by the elementary Chebyshev bound and partial summation, and $\log V>.99\log Z$.

Fix $0<\eta<1/20$. For each integer $m$ put
$$
 r_m=\max\big(\{0\}\cup
  \{\Re\rho-1/2:\ m-4\le\Im\rho\le m+5\}\big),\quad
 b_m=\eta\lfloor r_m/\eta\rfloor,\quad
 \sigma_m=1/2+b_m+2\eta .
$$
There are finitely many possible abscissae independent of $V$. Shift the piece of line 2 from height $m$ to $m+1$ to the vertical at $\sigma_m$. At the shared height $m$ keep the oriented join from $\sigma_{m-1}$ to $\sigma_m$. Every swept rectangle is zero-free and the reciprocal is regular at 1. In a dyadic height band $R\le |t|<2R$ the number of vertical pieces at a given $b_m=b$ is $O_{\eta,\nu}(R^{1-\Delta(b)+\nu})$, since each $b>0$ needs a nearby zero attaining that threshold, and each zero serves only boundedly many integers. The same count applies to joins classified by $b=\max(b_{m-1},b_m)$. In the band $|t|<2$ use $R=1$.

On every piece, for each fixed $\nu>0$,
$$
 |1/\zeta(z)|\ll_{\eta,\nu} (1+|\Im z|)^\nu. \tag{3}
$$
For large $|t|$ and $m\le t\le m+1$ consider a disk centered at $2+it$ of radius $2-\sigma_m+\eta/2$. This disk has a zero-free neighborhood since $r_m<b_m+\eta$ and all ordinates it meets were included. It contains no pole for these heights. The Euler logarithm continues across the disk, with real part bounded above by $C\log(2+|t|)$ from the elementary integral for $\zeta$ in the right half-plane. Its constant term is bounded by the Euler series at the center. For $n\ge1$ the $n$th Taylor coefficient is bounded by
$O(\log(2+|t|))(2-\sigma_m+\eta/2)^{-n}$ by integrating the nonnegative difference of the real-part bound and the real part against the circle's $n$th Fourier mode. Every fixed coefficient is also bounded uniformly by the Euler series in the disk of radius $1/2$. Divide by $\log(2+|t|)$ and use geometric domination on the smaller radius $2-\sigma_m$ to obtain $o_\eta(1)$ for the scaled logarithm. This proves (3) for the whole horizontal span $[\sigma_m,2]+it$, hence also on the joins, by using the adjacent box extending farther left. Bounded heights follow by compactness.

For a nonempty integer portion of $I_J$ take its enclosure $(A_J,B_J]$ with endpoints half a unit below and above its first and last integers. These enclosures are disjoint up to endpoints, with lengths at most $H$, and lie within $[V-1,2V]$. Within either parity of the cell index the left endpoints are separated by $\ge H$, and the right endpoints separately have the same property. Zero contributions can be omitted.

Here is an exact smooth form of Perron inversion that avoids a truncation convention. Take a nonnegative smooth function $\phi$ of integral one supported in $[-1,1]$ and let
$$
 P_V(z)=\int\phi(u)e^{zu/(16V^2)}du.
$$
This has bound $O_N((1+|t|/V^2)^{-N})$ by integration by parts on the strip in use. Multiplying an endpoint by $e^{u/(16V^2)}$ moves it by less than $1/2$ for every $V\ge2$. Mellin inversion of the smooth average of the interval indicators therefore gives the exact sum
$$
 \frac1{2\pi i}\int_{(2)} F(z)P_V(z)\frac{B_J^z-A_J^z}{z}\,dz. \tag{4}
$$
Indeed the Mellin transform of the indicator of the perturbed interval is the displayed difference kernel times the perturbation factor. Average before inversion to get a smooth compactly supported test on positive arguments. Absolute convergence on 2 permits termwise inversion. The smooth factor and (3) justify summing the shifted unit rectangles and dropping the two outermost horizontal edges at infinity.

## 3. Estimating all cells on the same contour

We record a form permitting a multiplier for the prime graphs below. Suppose the Dirichlet series in (4) has an extra analytic factor $M(z)$, itself represented by an absolutely convergent Dirichlet series on $\Re z=2$, with
$$
 |M(z)|\le C_\nu V^{-2\alpha(\Re z-1/2)+\nu}
$$
on the swept strip, for some $0\le\alpha<1/2$. For the original sum take $M=1,\alpha=0$. On a piece of abscissa $\sigma$ the endpoint power divided by $V^z$ contributes only constants. The total scale from the real power and the multiplier is at most
$$
 V^{1/2+(1-2\alpha)(b+2\eta)+\nu}
$$
for the piece class $b$ above. The value of $\alpha$ in this paragraph refers to the multiplier estimate and is unrelated to S5's divisor cutoff.

For a height band $R$ the absolute value of the endpoint difference kernel after removing $V^\sigma$ is $O(\min(G^{-1},R^{-1}))$, by integrating $x^{z-1}$ over the enclosure or by the triangle inequality. Hence (3) and the piece count bound its pointwise contribution by
$$
 \ll_{\eta,\nu,N}
 V^{1/2+(1-2\alpha)(b+2\eta)+2\nu}
 (1+R/V^2)^{-N}R^{1-\Delta(b)+2\nu}
 \min(G^{-1},R^{-1}).
$$
Ignoring the small losses, the frequency factor peaks at $R=G$. Sum dyadically, absorb powers $R^{O(\nu)}$ through $R=V^2$ into $V^{O(\nu)}$ and use the smooth decay thereafter. This gives
$$
 \left|\sum_{n\in I_J}[\text{coefficient of }F M](n)\right|
 \ll_\epsilon V^{1/2+\epsilon}
 \max_{0\le b\le a} V^{(1-2\alpha)b}G^{-\Delta(b)} . \tag{5}
$$
Here and below take $\eta,\nu$ small relative to the requested tolerance before choosing horizons. The same holds with different eligible $M$ for each cell. At $\alpha=0$ and $G\le V^{1/3}$ the maximum occurs at $a$ by the 3-Lipschitz bound, proving (2).

**Square sum with a common multiplier.** Consider first a vertical class, with common $\sigma=1/2+b+2\eta$. The Fourier weight on its part of the band, including $V^{it}$ and all factors except $V^\sigma$ and the difference kernel, has squared $L^2(dt)$ norm bounded by
$$
 V^{-4\alpha(\sigma-1/2)+O(\nu)} (1+R/V^2)^{-2N}
 R^{1-\Delta(b)+O(\nu)} .
$$
Use $dq$ with $q=\log(x/V)$ on a fixed bounded interval. If $R\le G$, the cell integral is $V^\sigma$ times the integral of the Fourier synthesis of this weight against $e^{\sigma q}dq$ on a log interval of length $O(1/G)$. Cauchy–Schwarz, disjointness and Plancherel show that its summed square costs at most a constant times $V^{2\sigma}/G$ times the displayed bound.

At $R>G$ divide the weight by $\sigma+it$ and sample the Fourier synthesis at each log endpoint. For samples separated by $\gg1/G$ and bandwidth at most $2R$, the sum of squares is at most $O(R)$ times the squared Fourier norm. Indeed on a disjoint neighborhood of length $\asymp 1/R$ about each point bound its value squared by a constant times $R$ times the local squared integral plus $R^{-1}$ times the local squared derivative integral, then sum and apply Plancherel. Use the two parities and endpoint types separately. The resulting cost is $O(V^{2\sigma}/R)$ times the displayed bound.

For completeness horizontal joins obey **the same bounds**. At a fixed real coordinate $\sigma$ along them, sum over integer heights $m$ whose joins contain that coordinate, with the appropriate orientations. The weight is now a finite sequence with the same squared norm bound using counting measure. The synthesis is a trigonometric polynomial of period $2\pi$. Use Parseval on a bounded number of periods instead of Plancherel, with the same derivative estimate. Finally integrate in $\sigma$ by Minkowski over a bounded interval. The bound for $V^{2\sigma-4\alpha(\sigma-1/2)}$ is taken at the rightmost possible abscissa of the class. Omitting these joins or treating their pointwise absolute sum as a square sum would not justify (1).

Both frequency regimes thus give the factor $R^{1-\Delta(b)}\min(G^{-1},R^{-1})\le G^{-\Delta(b)}$ up to the stated losses. Summing square roots of band bounds and then squaring gives
$$
 \sum_J\left|\sum_{n\in I_J}[\text{coefficient of }F M](n)\right|^2
 \ll_\epsilon V^{1+\epsilon}
 \max_{0\le b\le a} V^{2(1-2\alpha)b}G^{-\Delta(b)}. \tag{6}
$$
For $\alpha=0$, $G\le V^{2/3}$ suffices for the maximum at $a$. Every coarse level has $G\le V^{1/2+o(1)}$. This proves (1).


## 4. Opposed products and a single fixed depth

Let $N_J$ be the raw unsigned count, $T_J$ the number removed and $r_J$ the surviving charge. Set
$$
 \delta_y=\zeta(2)^{-1}\prod_{p\le y}p/(p+1),\qquad D_J=N_J-H\delta_y .
$$
From the counts of survivors of signs $\sigma,-\sigma$ subtract the same center $(H\delta_y-T_J)/2$ and call the results $p,m$ in that order. Then
$$
 Q_J^\sigma=4[p]_+[-m]_+=\big[[\sigma r_J]_+^2-D_J^2\big]_+. \tag{7}
$$
Indeed $2p=D_J+\sigma r_J$ and $2m=D_J-\sigma r_J$, so both factors are strictly positive exactly when $\sigma r_J>|D_J|$. This identity includes every removed row once. For the raw population $r_J=f_J$. It still holds that $r_J=f_J$ after removing any family of disjoint opposite pairs internal to the cell, including targets and spent partners of the [three-stage construction in the specified window](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/research/RHRC/integration/opica_round6/evidence/step4-nested-cuts-2026-11-20/NESTED_SIGNED_OBSTRUCTION.md). The common aligned pairing cells have width at most $V^{.58+o(1)}$, strictly below all tested widths. This invariance need not hold on a single fingerprint or for arbitrary deletions.

We use the following disjoint estimate, recalling its proof to specify uniformity. On any disjoint collection of integer intervals of the shell, using $H=|J|$ separately in each $D_J$,
$$
 \sum_J |D_J|^2\le V^{1+o(1)}. \tag{8}
$$
Expand the characteristic function by inclusion–exclusion with squarefree $h$ supported on primes through $y$ and squares $\ell^2$ of integers with all prime factors above $y$. The expected value of this expansion is $\delta_y$ by multiplication of the local factors. The discrepancy for divisibility by $h\ell^2$ has absolute value at most one on each interval, and summed absolute value at most $3V/(h\ell^2)$ by disjointness. Its vector norm is at most the square root of that sum. For $\ell\le\sqrt{2V/h}$ sum these norms by the harmonic bound. Above this cutoff use the absolute sum itself, as no multiples occur. The combined norm for fixed $h$ is $O(\sqrt{V/h}\log(2V))$, also for $h>2V$. Minkowski and $\sum_h h^{-1/2}\le\prod_{p\le y}(1+p^{-1/2})=V^{o(1)}$ prove (8).

Choose once and for all $0<u<c<1/4$ and one polarity. In each shell write $L=\lfloor uj\rfloor$, $K=\lfloor cj\rfloor$. Define

* $S(c;Z)$ as the sum of $Q_J^\sigma/V$ over the complete shells at depth $K$, without the factor $2^{-K}$.
* $S_{\rm cut}(u,c;Z)$ as the sum over shells of the minimum of the same normalized sum over complete stopping cuts with depths in $[L,K]$.
* $S_*(u,c;Z)$ as the corresponding minimum allowing local prime graphs as specified in §6, applied on the raw source.
* $P(u,c;Z)$ as the largest, over whole shells and surviving labels of the chosen sign, of the minimum $Q_J^\sigma/V$ along that label's ancestors from $L$ through $K$. An empty maximum is zero.

By (1), (2) and (7), with the empty graph and the last level admissible,
$$
 1+S_*\le1+S_{\rm cut}\le1+S\le Z^{2a-cd+o(1)},\qquad
 1+P\le Z^{2a-2cd+o(1)}. \tag{9}
$$
The exponents are nonnegative since $d\le2a$. For the path bound it suffices to inspect the last cell. The upper for $S$ applies as well to the maximum over cuts if $c$ in the exponent is replaced by $u$, by summing (1) over eligible levels.

We now use the earlier P12 paper's separate lower result, equation (P2) and its appendix, for the precise raw source of §1,
$$
 1+E_\sigma(Z)=Z^{2a+o(1)} \quad\text{for either fixed sign}. \tag{10}
$$
That lower uses the zeta detector. Equations (1)–(9) are independent of this lower. In (10) the raw weighted opposed sum $\sum_{V,k,J}Q_J^\sigma/(V2^k)$ can replace $E_\sigma$ by (7) and (8) on each whole level, with total error $Z^{o(1)}$.

Consequently, for **any one** of $A=S,S_{\rm cut},S_*,P$,
$$
 1+A\le Z^{o(1)}(1+E_\sigma)^{1-\gamma},
 \qquad
 \gamma=\begin{cases}4c/3&A=P,\\2c/3&\text{otherwise}.\end{cases} \tag{11}
$$
This follows because $d\ge4a/3$. For that single test, the following arithmetic statement is equivalent, at the same paper status as (10), to $a=0$,
$$
 \boxed{\quad\forall\epsilon>0,\ \forall B,\ \exists Z>B:
 \quad 1+A\ \ge\ Z^{-\epsilon}(1+E_\sigma).\quad} \tag{12}
$$
If $a=0$ the right side is eventually at most one. If $a>0$, (9) and (10) give a strict power drop in the ratio for every sufficiently large $Z$. In particular the question can be posed as a **lower comparison** between two observable energies at one fixed window. Neither the numerator nor the denominator in (12) involves any zero. A proof of (12) from arithmetic alone is still needed.

## 5. Many simultaneous paths of actual labels

For $a>0$ assume $0<u<c<\min(2a,1/4)$. On every sufficiently late horizon and for each polarity, one shell has at least $Z^{ud-o(1)}$ paths with distinct depth-$L$ ancestors, each represented by a true surviving label of that polarity, on which
$$
 \frac{Q_J^\sigma}{V}\ \ge\ \frac{Z^{2a-o(1)}}{G^2}
 \qquad\text{at every level } L\le k\le K. \tag{13}
$$
The positivity in (13) continues through $c\ge a$ in this range even when the displayed lower tends to zero. The representatives can all be required to share one fingerprint whenever the prescribed partition of labels has at most $Z^{o(1)}$ classes.

Indeed (1) with the native weights shows that levels $k\ge L$ contribute at most $Z^{2a-.99u+o(1)}$ to (10). Earlier levels therefore contain a cell $I$ with
$$
 \sigma f_I/\sqrt V\ge Z^{a-o(1)} ,
$$
since the sum of $2^{-k}$ over all cells, levels and shells is $Z^{o(1)}$. The bound (2) forces $V=Z^{1-o(1)}$ and the depth of $I$ to be $o(j)$. Starting with the actual survivors in $I$, cancel opposite signs inside each depth-$K$ cell, then among the remainders in each parent and so on up to $I$. This is a counting argument, leaving all costs unchanged. There are exactly $\sigma f_I$ remaining representatives of the chosen sign. In any descendant $J$ at eligible depth there are at most $[\sigma f_J]_+$ such representatives.

Discard every representative passing through a cell where $\sigma f_J/\sqrt V < Z^{a-\delta}/G$. This costs at most $\sqrt V Z^{a-\delta}$ per level. One may take $\delta\to0$ sufficiently slowly to keep this loss negligible even after summing levels, using the lower for $I$. Also discard representatives passing through a cell where $|D_J|\ge[\sigma f_J]_+/2$. At each level this costs at most $2\sum_J|D_J|\le\sqrt V Z^{c/2+o(1)}$ by (8). This loss is negligible because $c<2a$. Thus $\sqrt V Z^{a-o(1)}$ representatives remain, and the same lower in exponent holds in a most populous fingerprint. Equation (7) gives (13) on all their paths.

By (2) at most $\sqrt V Z^{a+o(1)} G^{-d}$ of these representatives can inhabit any one cell. At every eligible level they therefore occupy at least $G^d Z^{-o(1)}$ distinct cells. Selecting one per occupied depth-$L$ cell proves the disjoint path count. The products are still computed from all rows in each cell. No excess of the same sign within an isolated fingerprint is inferred.

Finally any stopping cut partitions $I$ into at most $G_K=2^{s_Z+K}$ cells. Cauchy–Schwarz on the surviving representative counts in that cut, or directly on the signed excess followed by (8), gives
$$
 S_{\rm cut}(u,c;Z)\ge Z^{2a-c-o(1)}.
$$
This is compatible with (9) since $d\le1$.


## 6. A wider range for the local graph optimization

Use the [local prime graph rules](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/research/RHRC/integration/opica_round6/evidence/step4-nested-cuts-2026-11-20/LOCAL_PRIME_GRAPH_CUTS.md). Fix $0<\alpha<1/2$ and a maximum degree schedule $D(V)=V^{o(1)}$ or smaller. At a stopped cell choose any one simple graph on primes $p\ge V^\alpha$ with that degree cap. Remove each raw label divisible by the endpoints of some edge, counting it once. Choices may vary by cell using all observed labels. In this branch no prior matching is made. Write $g_J$ for the removed charge. Formula (7) applies with $r_J=f_J-g_J$ and the raw unsigned discrepancy.

It suffices to keep primes through $2V$, which eventually all exceed $y$ when restricted by the lower cutoff. For a nonempty edge set $A$, let $h_A$ be the product of its distinct incident primes. The multiplier appropriate for $g_J$ is
$$
 M(z)=\sum_{\varnothing\ne A,\ h_A\le2V}
 (-1)^{|A|+1}\mu(h_A)h_A^{-z}
 \prod_{p\mid h_A}(1-p^{-z})^{-1}.
$$
Indeed on $n\le2V$ the coefficients of $F M$ coincide with the deleted signed labels. The reciprocal local factors remove the possibility of repeating any incident prime in the cofactor. The outer signs implement inclusion–exclusion even for overlapping edges.

There are only boundedly many abstract graph patterns since $h_A\le2V$ implies at most $(1+o(1))/\alpha$ vertices. For a connected component on $l\ge2$ vertices, sum first by its smallest prime $p$. Assign the other primes along a spanning tree in at most $(1+D(V))^{l-1}$ ways up to a pattern constant. For $\sigma=\Re z\in[1/2,2]$ the component's absolute cost is at most
$$
 V^{o(1)}\sum_{V^\alpha\le p\le2V}p^{-l\sigma}
 \ \le\ V^{-\alpha(l\sigma-1)+o(1)} ,
$$
using a harmonic sum after pulling out $p^{1-l\sigma}$. The finite inverse Euler factors are bounded since the number of vertices is bounded. Multiply these estimates, allowing relaxed distinctness between components. At least one component is present and $l\sigma-1\ge2(\sigma-1/2)$, proving the multiplier bound of §3 with uniform losses. For each cell fix its own graph and extend that same rule to the entire shell in (5).

Consider a cut of the early cell $I$ in §5. At any depth $k$ write $\tau=\log G/\log V\le c+o(1)$. By (5), using at most $G$ cells, the normalized sum of absolute removed charges is bounded over the entire cut by
$$
 V^{-1/2}\sum_{J\subseteq I,\ J\text{ stopped}}|g_J|
 \ \le\ V^{\max_{0\le b\le a}\{c(1-\Delta(b))+(1-2\alpha)b\}+o(1)}
 \ \le\ V^{c+[1-2\alpha-4c/3]_+a+o(1)} . \tag{14}
$$
This uses $1-\Delta(b)\ge0$ to replace $\tau$ by its upper bound, then $\Delta(b)\ge4b/3$. Summing over levels costs only a logarithm. In particular (14) has exponent strictly below $a$ if
$$
 c<a,\qquad c(1-4a/3)<2\alpha a.
$$
This extends the previous sufficient range $c<2\alpha a$. The remaining signed charge of the stopped cells under $I$, oriented by $\sigma$, is then at least $\sqrt V Z^{a-o(1)}$. There are at most $G_K$ such cells. Cauchy–Schwarz and (8) give $S_*\ge Z^{2a-c-o(1)}$ throughout the extended range, uniformly in the chosen cuts and graphs. Consequently a cofinal upper $S_*\le C Z^\lambda$ with $\lambda\ge0$ would imply
$$
 a\le\max\left\{c,\ \frac{c}{2\alpha+4c/3},\ \frac{c+\lambda}{2}\right\}. \tag{15}
$$
For example $\alpha=1/10$, $c=1/20$ and $\lambda=0$ would give $a\le3/16$ in place of $1/4$. The cofinal upper in this example is hypothetical.

**If only a limited number of distinct graphs is used**, one more gain follows. Suppose at most $V^{w+o(1)}$ graphs are used in each shell, $0\le w\le c$. This restriction is on the realized choices, with no prescribed list. For each depth apply (6) to all cells with each fixed graph. Summing those bounds over distinct graphs bounds the actual sum of squares. Cauchy–Schwarz over the at most $G$ actual cells gives in place of the last exponent in (14)
$$
 \frac{c+w}{2}+[1-2\alpha-2c/3]_+ a .
$$
Taking the better bound, the same lower and ceiling follow for this restricted optimization, with the maximum in (15) replaced by
$$
 \max\left\{\min\left(\max\{c,c/(2\alpha+4c/3)\},
 \max\{(c+w)/2,(c+w)/(4\alpha+4c/3)\}\right),(c+\lambda)/2\right\}.
$$
For a single graph across the whole cut, there is also a direct observation. Its total signed removal from $I$ equals the charge deleted from $I$ by that graph. Equation (5) at $I$ bounds this after normalization by $V^{(1-2\alpha)a+o(1)}$. This is strictly below exponent $a$ for $a>0$, so no extra threshold is needed for a single graph beyond $c<2a$ for the positive summed lower.



## 7. A second bound and the endpoint $\Theta=1$

In the unrestricted optimization of §6, integer counting gives a useful complementary ceiling. For an edge $p<q$ with $pq\le2V$, count its multiples in $J$ by $H/(pq)+1$. Each smaller endpoint $p$ has at most $D(V)$ partners and satisfies $p\le\sqrt{2V}$. Thus even the **number** of removed labels in $J$ is at most
$$
 D(V)\left(H\sum_{n\ge V^\alpha}n^{-2}+\sqrt{2V}\right)
 \le V^{o(1)}(H V^{-\alpha}+\sqrt V).
$$
A stopping cut under $I$ has total width at most $V$ and at most $G_K$ members. This gives another exponent $\max(1/2-\alpha,c)$ in (14). In particular the middle entry $c/(2\alpha+4c/3)$ in (15) can be replaced by
$$
 \min\{c/(2\alpha+4c/3),\ 1/2-\alpha\}.
$$
Taking either sufficient bound is valid because they both hold uniformly on the same adaptive family.

At the extreme displacement $a=1/2$ this simple bound controls all $\alpha>0$ in scope. Here $d=1$, and the lower bounds from §§5–6 and the upper bounds in (9) meet. On every sufficiently late horizon, in the logarithmic sense,
$$
 1+S_*= Z^{1-c+o(1)},\quad
 1+S_{\rm cut}= Z^{1-c+o(1)},\quad
 1+S= Z^{1-c+o(1)},\quad
 1+P= Z^{1-2c+o(1)} .
$$
Conversely even attaining one of these exponents in the **upper limit** forces $a=1/2$, since $2a-c\Delta(a)$ and $2a-2c\Delta(a)$ are strictly increasing for $c<1/4$ by the 3-Lipschitz bound. These are endpoint equivalences and make no claim that zeros approach real part one.

## Checks and status

Running `python3 Native_checks.py` tests the local graph multipliers on all 64 simple graphs on four primes, with $y=3$, $V=4096$. The run covered 262,144 label/graph combinations (153 rough squarefree instances with multiple edges), 8,064 oriented cost identities including paired removal, and 800 exact rational comparisons of the exponent inequalities in §6. The small shell tests exercise the local identities only. They are separate from the asymptotic whole-shell detector.

The analytic costs are strict relative power savings for the genuine native labels when $a>0$. They give the fixed-window criterion (12) and additional necessary features of an obstruction. The absolute small upper required for the energy, or the independent lower comparison in (12), is open. None of these analytic arguments has been kernel-checked in Lean.
