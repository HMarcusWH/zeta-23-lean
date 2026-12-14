# S5 — A direct proof of both discarded-field comparisons

This addendum uses the notation, twisted-prefix estimate (12), and sampling hypotheses of **S5.md**. It proves at paper level the predicates [CutoffComparison and FieldError](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Native/S5/SignedWindow.lean#L30-L55), in their respective scopes below. A second difference at the actual Green knots suffices for the high-frequency estimate. The independent strict saving remains open.

## 1. Removing small Möbius divisors for any fixed order

Let $j\ge1$ be fixed, $p=2j-1/2$, and write $G_j(v)=\mathrm{greenSampling}(j,e^v)$. Use the actual sampling premise
$$
 |G_j(v)-B_j(v)|\ll_j(1+v)e^{-pv}\qquad(v\ge0),
$$
with $B_j$ a sum of $e^{\pm v/2}$ times polynomials of degree at most $j+1$. The order-one bound is proved in S5.md. For completeness, here is a direct proof in all fixed orders matching [green_sampling_em](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Native/S5/GreenSamplingEM.lean#L35-L41).

On $u\ge0$, the kernel $g_j$ equals $e^{u/2}P(u)+e^{-u/2}Q(u)$ for polynomials of degree at most $j-1$, by induction in the convolution formula. Use this same analytic expression $g_j^+$ on the entire real line for the following quadrature only. Near zero, $g_1(u)=O(u)$ and convolution shows $g_j(u)=O(u^{2j-1})$. Thus all derivatives of the analytic branch through order $2j-2$ vanish at zero.

For $x=e^v\ge1$, apply real-endpoint Euler–Maclaurin through order $2j$ to
$$
 f_x(y)=\frac{\log y}{\sqrt y}g_j^+(\log(x/y))
 =\sqrt x\,\frac{\log y}{y}P(v-\log y)+x^{-1/2}\log y\,Q(v-\log y),\qquad 1\le y\le x.
$$
This sums exactly $G_j(v)$ including the integer upper endpoint. The formula follows by integrating the centered fractional part repeatedly as in (5) of S5.md, retaining the boundary terms at $1,x$. Boundary multipliers are bounded periodic functions of the endpoint. At $x$ all derivatives through order $2j-2$ vanish, and the term of order $2j-1$ is $O_j((1+v)x^{1/2-2j})$. Every derivative at $1$ belongs to the fitted background as a function of $v$. Substituting $u=\log y$ in the ordinary integral gives
$$
 \sqrt x\int_0^v uP(v-u)du+x^{-1/2}\int_0^v e^u uQ(v-u)du.
$$
The first polynomial has degree at most $j+1$ and the second integral has the required two exponential branches by repeated integration of a polynomial times $e^u$.

For the remaining integral against the bounded periodic kernel of order $2j$, extend the upper endpoint to infinity using $g_j^+$. After differentiation in $y$, its two branches are bounded for $y\ge1$ by a constant times
$$
 (\sqrt x\,y^{-2j-1}+x^{-1/2} y^{-2j})(1+\log y)(1+|v-\log y|)^{j-1}.
$$
The full integral thus converges coefficient by coefficient and is again a background, with degree at most $j-1$ in each branch. The tail $y\ge x$ is $O_j((1+v)x^{1/2-2j})$ by substituting $y=xw$ and using $2j\ge2$. This proves the claimed all-order estimate.

Take any integer interval $J\subseteq[1,V]$ with $1\le V\le A$. On $I$ and $m\in J$ one has $b=\log(A/V)\le t-\log m\le T$. Truncate $G_j-B_j$ to the closed interval $[b,T]$, setting it to zero elsewhere, and call the result $f$. Then
$$
 \|f\|_2\ll_j (1+T)e^{-pb},\qquad \operatorname{Var}(f)\ll_j T^{O_j(1)}X^{1/2}.
$$
For the second bound, the causal Green kernel is nonnegative and nondecreasing. This follows for the first order by its formula and for higher orders by convolution. It is at most $e^{v/2}v^{j-1}/(j-1)!$ on $v\ge0$ by induction. Hence $G_j$ is nondecreasing and $G_j(T)\ll_j e^{T/2}(1+T)^{j+1}$ by summing $(\log k)/k$. Integrating the derivative of the fitted background and including both endpoint jumps gives the stated variation.

Let $F_J(t)=\sum_{m\in J}\mu(m)m^{-1/2}f(t-\log m)$. Its transform is $\widehat f$ times the signed polynomial $D_J(\tau)=\sum_{m\in J}\mu(m)m^{-1/2-i\tau}$. For any fixed $C>0$ and $|\tau|\le X^C$, (12) and partial summation give
$$
 |D_J(\tau)|\ll_{C,\epsilon} V^a X^\epsilon.
$$
This follows by taking the parameter in (12) less than $\epsilon/(2C+6)$ and subtracting the two prefixes. The endpoint $a=1/2$ follows by absolute summation. Outside this band use $|D_J|\ll\sqrt X$ and $|\widehat f(\tau)|\le \operatorname{Var}(f)/|\tau|$. Plancherel, with these separate bounds on the two frequency ranges, gives
$$
 \|F_J\|_2\ll_{C,j,\epsilon}
 T^{O_j(1)}( V^a X^\epsilon e^{-pb} + X^{1-C/2} ).
$$
Take $C>2p+4$. By Cauchy–Schwarz on the interval of length $2\log T$, and reducing the initial tolerance, we obtain
$$
 \|F_J\|_{L^1(I)}\ll_{j,\epsilon} X^\epsilon V^a (V/A)^p . \tag{F1}
$$

To match the source, collecting $\mu*\log=\Lambda$ expresses the local ramp as the sum over all $m$ with $A<mk\le e^t$. For each retained divisor $m$ the completed sampling sum includes the older terms $mk\le A$. Their Green translates on $I$ are linear combinations of $e^{\pm t/2}$ times polynomials of degree at most $j-1$. Indeed the first kernel has this form on the positive branch, and integrating its convolution with such a combination increases the allowed degree by at most one. At equality the kernel value is zero. The translated sampling fits and the entire older history are therefore an admissible background on the same interval. Subtracting them does not affect the quotient. The triangle inequality in both directions shows that the difference of the two quotient distances is bounded by the norm of the remaining field.

For $J=[1,\lfloor A^{1-\alpha}\rfloor]$, $V=A^{1-\alpha}$, (F1) proves
$$
 |\mathrm{localQuotient}(j,X)-\mathrm{longQuotient}(j,\alpha,X)|
 \ll_{j,\alpha,\epsilon} X^{a-\alpha(p+a)+\epsilon}\qquad(0<\alpha<1).
$$
A smaller initial tolerance absorbs the constant into the eventual unit-amplitude estimate. This gives CutoffComparison with the sampling bound just proved.

## 2. High frequencies at order one

Keep $R_X$ as in S5.md. For $Z\ge2$ and $h=1/Z$ let $\Delta_h^2R_X(v)=R_X(v+h)-2R_X(v)+R_X(v-h)$. Then
$$
 \|\Delta_h^2 R_X\|_2\ll (T+\log Z)^{O(1)} Z^{-3/2}. \tag{F2}
$$

For $v\ge\log Z$ all three arguments are positive and the sampling envelope gives (F2) on this half-line by direct integration. On the other half-line use convolution of the distributional second derivative with the tent $(h-|u|)_+$. Only $v\le\log Z+h$ in the second derivative is needed. The ordinary part has $L^2$ norm at most $(T+\log Z)^{O(1)}\sqrt Z$ on that region. Indeed its negative branch is a cutoff times the fitted background and its positive branch between knots is $S/4-B''$, bounded by $O((1+v)^2e^{v/2})$. The tent has $L^1$ norm $h^2$.

The singular part consists exactly of masses $(\log k)/\sqrt k$ at $\log k$ for $2\le k\le e^hZ$. The derivative jump is one for the original Green kernel, and the smooth cutoff equals one at the knots. Consecutive knots here are at distance at least $1/(e^h Z+1)$, hence the translated tents overlap with bounded multiplicity. Their squared $L^2$ norm after summing is at most a constant times
$$
 h^3 \sum_{2\le k\le e^h Z}\frac{(\log k)^2}{k}
 \ll h^3 (1+\log Z)^3 .
$$
This proves (F2), including the contributions meeting the dividing point.

The Fourier multiplier has modulus $4\sin^2(h\tau/2)$, bounded below for $Z\le|\tau|\le2Z$. By Plancherel and a dyadic sum,
$$
 \|\widehat R_X\|_{L^2(|\tau|>H)}
 \ll (T+\log H)^{O(1)}H^{-3/2},\qquad H\ge2. \tag{F3}
$$

## 3. Original band and exact loss

Take $j=1$, $M=\lfloor A^{3/4}\rfloor$, $U=\lfloor A X^{-1/8}\rfloor$, $N=\lfloor X/2\rfloor$ and $H=X^{1/8}$. Eventually $M<U<N$. Subtract the translated fits and old history as above. Precisely, the background to add back to the corrected field is
$$
 B_*(t)=\sum_{M<m\le N}\frac{\mu(m)}{\sqrt m}
 \left[B_1(t-\log m)-
 \sum_{k\le A/m}\frac{\log k}{\sqrt k}
 (e^{(t-\log(mk))/2}-e^{-(t-\log(mk))/2})\right].
$$
The inclusive old endpoint is required. This is a real background of the permitted degrees. On $I$ the corrected long field is exactly the sum of translates of $R_X$ over $M<m\le N$ because the cutoff is identically one there for all these translates.

The part $M<m\le U$ costs $O_\epsilon(X^{7a/8-3/16+\epsilon})$ in $L^1(I)$ by (F1) with $V=A X^{-1/8}$. For $U<m\le N$, multiply (F3) by the bound $O_\epsilon(X^{a+\epsilon})$ for the signed polynomial on $H<|\tau|\le X^6$. Above $X^6$ use (F3) again with the trivial polynomial bound $O(\sqrt X)$. Plancherel and Cauchy–Schwarz on $I$ now give
$$
 \int_I|\mathrm{longMobius}(1,1/4,X,t)-B_*(t)-P_{U,H}(t)|\,dt
 \ll_\epsilon X^{a-3/16+\epsilon}.
$$

The long field is a finite sum of continuous translates on this interval, and the band integral is continuous by dominated convergence on the finite frequency interval. These facts address both integrability conditions. As before a smaller initial tolerance absorbs the constant. This proves FieldError at paper level and yields the recorded quotient comparison. The retained saving is a separate estimate. Its precise obstruction is equation (3) of S5.md.
