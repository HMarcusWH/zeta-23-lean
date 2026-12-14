# Extending the determinant range to 272 by a local zero-free estimate

**Result on paper.** With the exact drifting cutoff and physical normalization of the [two-vector test](../../sources/spectral/Determinant.tex), the following bound holds
$$
 \boxed{ \Delta_j(L)\ge -\exp(-L/40000)\quad
 \text{if }L\ge16,\ \ j\in\mathbb N,\ j\ge1,\quad 1/j+L^{-1/4}\ge1/272. } \tag{1}
$$
This includes all $L\ge16$ at each $1\le j\le272$, and every $j$ through $L=272^4=5\,473\,632\,256$. It follows by proving an additional local zero-free region. The outside inputs are those of [HighJets](HighJets.md), together with classical identities for the completed zeta function and the digamma function. This argument uses positivity on prime powers and does not provide a purely spectral closure. It uses no imported project upper bound. The unbounded-$j$ condition remains open.

**Method and attribution.** The logistic multiplier here is the ideal weight in [Bellotti, Trudgian and Yang, equations (14)–(16)](https://arxiv.org/pdf/2603.21490#page=5), with their $\theta$ and integer trigonometric polynomial from Section 4. We treat that multiplier directly. The correction at the trivial zeros in Section 2 makes a nonzero initial derivative harmless. This avoids transferring any numerical estimate outside the parameter ranges of the preprint's iteration lemma. We use neither its final zero-free assertion nor its numerical constants for the explicit formula. The two fixed scales used below are independent of the displacement of the hypothetical zero.

## 1. Two local bounds

Write $H=3\cdot10^{12}$. For a nontrivial zero $\rho=\beta+i\gamma$ with $\gamma\ge H$, we will prove
$$
 \begin{array}{ll}
 1-\beta>0.00645 & (H\le\gamma\le 18H),\\
 1-\beta>0.00745 & (H\le\gamma\le 1.1H).
 \end{array} \tag{2}
$$
Reflection covers the left half and conjugation covers negative heights.

Take $t\in[H,U]$ and let $T=16t+H/4$. The two stages use the following exact decimals. Denote $B=1-\sigma$. At the start of each row we need $\beta\le\sigma$ at all $|\gamma|\le T$.

| Stage | $U$ | $B$ | $\eta$ | Target $d$ for $1-\beta>d$ |
|---|---:|---:|---:|---:|
| 1 | $18H$ | 0.00500 | 0.00650 | 0.00645 |
| 2 | $1.1H$ | 0.00645 | 0.00740 | 0.00745 |

For stage 1, $T\le289H$. [Platt–Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) gives the initial range through $H$, and [Mossinghoff–Trudgian, Theorem 1](https://arxiv.org/pdf/1410.3926#page=3) gives the rest since $0.005\cdot5.573412\log(289H)<1$. Stage 2 has $T\le17.85H$ and uses the conclusion of stage 1. The proof of each row is identical once its input is supplied.

## 2. A version of the explicit formula for nonzero initial derivative

For a real $C^2$ function $f$ of compact support on the closed half-line write
$$
 F(z)=\int_0^\infty e^{-zu}f(u)\,du,\qquad
 R(z)=F(z)-f(0)/z,\qquad G(s)=\tfrac12\psi(1+s/2)-\tfrac12\log\pi ,
$$
where $\psi=\Gamma'/\Gamma$. For $\Re s>0$ the identity is
$$
 \sum_{n\ge1}\Lambda(n)n^{-s} f(\log n)
 =F(s-1)-\sum_\rho F(s-\rho)+f(0)G(s)
                 -\sum_{n\ge1} R(s+2n). \tag{3}
$$
Every zero in this note is counted with multiplicity. For the complex sum over zeros use symmetric pairs $\rho,1-\rho$ and their conjugates. Its real part is absolutely convergent at each fixed $s$. In particular the factor outside $G(s)$ is the actual initial value, including any multiplier in $f$.

**Proof.** From the genus-one product and $\xi(s)=\xi(1-s)$,
$$
 -\frac{\zeta'}{\zeta}(z)=\frac{1}{z-1}-\sum_\rho\frac1{z-\rho}
                           +G(z),\qquad
 G(z)=G(0)+\sum_{n\ge1}\left(\frac1{2n}-\frac1{z+2n}\right).
$$
Indeed subtracting the logarithmic derivatives at $z$ and $1-z$ cancels the constant in the product and gives the paired zero sum. The second identity is the usual digamma series.

First suppose $\Re s>1$ and fix $1<b<\Re s$. On the line $z=b+iy$, twice integrating by parts gives $R(s-z)=O_{f,s,b}((1+y^2)^{-1})$. Fourier inversion on the function $(f(u)-f(0))e^{-(\Re s-b)u}$ on $u\ge0$, extended by zero to $u<0$, yields
$$
 \frac1{2\pi i}\int_{(b)}R(s-z)\left(-\frac{\zeta'}{\zeta}(z)\right)\,dz
 =\sum_{n\ge1}\Lambda(n)n^{-s}\big[f(\log n)-f(0)\big].
$$
There is no half-value contribution because the function vanishes at the origin. Integrating a constant against the same kernel gives zero. For $\Re r<b$ the integral against $1/(z-r)$ is $R(s-r)$ by closing to the left. On that half-plane the integration-by-parts bound is uniform for large $|z|$.

For completeness, pair $\rho$ and $1-\rho$ before integrating. With $v=|\Im\rho|\ge 2(1+|b|)$, the paired rational function at $z=b+iy$ is $O_b((1+|y|)/v^2)$ for $|y|\le v/2$. In the band $v/2<|y|\le 2v$ use $O_b((1+||y|-v|)^{-1})$ and outside it use $O_b(1/|y|)$ for $|y|>2v$. Multiplying by the kernel bound gives an integrated absolute bound $O_{f,s,b}(\log(2+v)/v^2)$, summable by the unit-interval zero count below. For the digamma series split at $|y|=n$ and use respectively $O_b((1+|y|)/n^2)$ and $O(1/n)$ for the grouped difference. This gives the same summable estimate. Adding $f(0)(-\zeta'/\zeta)(s)$ proves (3). The paired series converge locally uniformly in $\Re s>0$ by the same integration-by-parts expansion at infinity, so analytic continuation proves (3) there. This computation is why a nonzero $f'(0)$ is allowed.

## 3. The exact weight and the pairing of the zeros

Take $\theta=1.1338$, $q=\theta\cot\theta$, $D=2q$ and
$$
 b_0(v)=\sec^2\theta\,(\cos(v\tan\theta)-\cos\theta)
              \mathbf 1_{[-q,q]}(v),\qquad
 w(x)=\int_\mathbb R b_0(v)b_0(v-x)\,dv .
$$
Here $w\ge0$ is even and supported on $[-D,D]$. The continuous, piecewise smooth $b_0$ belongs to $H^1$, hence $w$ is $C^2$ with second derivative the negative autocorrelation of $b_0'$. Thus $w'(0)=0$ and, by Cauchy–Schwarz,
$$
 D<1.06,\quad \|w\|_\infty=w(0)<6,\quad
 \|w''\|_\infty\le D\sec^4\theta\tan^2\theta<200,\quad
 \|w'\|_\infty\le\sqrt{6\cdot200}<35 .
$$
The value $w(0)=\sec^2\theta(\theta\tan\theta+3\theta\cot\theta-3)$ follows by integration.

Use $a_*=2\sigma-1$ and
$$
 h(u)=(1+e^{-a_*u})^{-1},\qquad
 f(u)=\eta w(\eta u)h(u)\qquad (u\ge0).
$$
Then $f\ge0$, $f(0)=\eta w(0)/2$. For $\Re z=0$, the real part of $F(z)+F(a_*-z)$ is the cosine transform of $\eta w(\eta u)$ on $[0,\infty)$ because $h(u)(1+e^{-a_*u})=1$. At $z=iy$ it equals $\tfrac12|\widehat b_0(y/\eta)|^2$ with the angular frequency convention. The other boundary has the same sign by reflection. The transform vanishes uniformly along the horizontal edges of increasingly tall rectangles by integration by parts. The harmonic minimum principle gives
$$
 \Re\big(F(z)+F(a_*-z)\big)\ge0
 \qquad(0\le\Re z\le a_*). \tag{4}
$$
Set $s_k=\sigma+ikt$, $0\le k\le16$. When $|\gamma|\le T$, the two zeros $\beta+i\gamma$ and $1-\beta+i\gamma$ give terms with arguments $z=s_k-\rho$ and $a_*-\bar z$. The row input in Section 1 puts both in the strip. Hence their real contributions have nonnegative sum by (4), including the singleton case $\beta=1/2$.

Assume for contradiction that there is a zero $\beta_0+it$ with $1-\beta_0\le d$. When $k=1$ the pair at ordinate $t$ contributes at least
$$
 F(d-B)+F(\sigma-d).
$$
Indeed $F(x-B)+F(\sigma-x)$ decreases for $x\le1/2$ since $F''\ge0$ on the real axis. We need this one pair only.


## 4. Explicit error budget

Since $h'\ge0$, $h'(0)<1/4$, $h''\le0$ on the positive half-line, one has
$$
 \|f''\|_1\le 200D\eta^2+35\eta^2+6\eta/4.
$$
For $\Re z\ge-B$ both rows satisfy $\exp(BD/\eta)<3$, and therefore
$$
 R(z)=\frac{f'(0)+\int_0^\infty f''(u)e^{-zu}\,du}{z^2},\qquad
 |\Re F(z)|\le |z|^{-2}\quad (-B\le\Re z\le1,\ z\ne0).
$$
For the last bound use $6\eta+6\eta/4+3\|f''\|_1<1$. Also $|R(z)|\le |z|^{-2}$ throughout $\Re z\ge0$, with $z=0$ excluded.

**Zeros beyond $T$.** For $u\ge H$, the number of positive ordinates in $[u,u+1]$ is bounded by $5(\log u+8)$. Indeed each contributes at least $1/5$ to $\Re(\xi'/\xi)(2+iu)$ in the real-part product. Its upper bound follows from $|\zeta'/\zeta(2+iu)|\le\sum_{n\ge2}\log(n)/n^2<2$, the two rational terms and $|\psi(z)-\log z|\le\pi/(2|\Im z|)$ for $\Re z>0$, $\Im z\ne0$. The latter follows by comparing $(z+n)^{-1}$ with the integral on each unit interval and integrating the derivative modulus. Put $Y=H/4$. For each $k$ the total absolute real contribution beyond $T$ is at most
$$
 10\sum_{n\ge0}\frac{43+\log(1+n/Y)}{(Y+n)^2}
 \le 10(43/Y^2+44/Y)<10^{-9}
$$
by reflection, $T\ge Y$, $\log T<35$ and integral comparison.

**Pole and trivial terms.** For $k>0$ one has $|\Re F(s_k-1)|\le1/H^2$ and $\sum_{n\ge1}|R(s_k+2n)|\le\pi/(4kt)<1/H$ by integral comparison. For $k=0$, $w(\eta u)\ge w(0)-100\eta^2u^2$ and $h(u)\ge1/2$ give $f(u)-f(0)\ge-50\eta^3u^2$. Therefore $-\sum_{n\ge1}R(\sigma+2n)\le100\eta^3\sum_{n\ge1}(\sigma+2n)^{-3}<25\eta^3$.

Use the nonnegative polynomial $P(v)=\sum_{k=0}^{16}a_k\cos(kv)$ given by the modulus square of $\sum c_\ell e^{i\ell v}$ divided by $\sum c_\ell^2$, where the integer tuple from the cited paper is
$$
 (4,-8,2,20,-9,-34,27,91,-27,-201,32,895,1949,2389,1896,949,239).
$$
All $a_k$ are positive. Here $a_0=1$, $a_1=865534/497079$, $a=\sum_{k\ge1}a_k=2919857/828465<4$. The total of the preceding error bounds, weighted by these coefficients, is below $10^{-4}$.

The gamma term of (3) obeys
$$
 f(0)\sum_k a_k\Re G(s_k)
 \le \eta w(0)\left(\frac a4\log t-1.5\right).
$$
Indeed $\psi(1+\sigma/2)\le\psi(3/2)=2-\gamma_{\mathrm{E}}-2\log2<0.037$, and for $k\ge1$ the stated digamma bound gives $\Re\psi(1+s_k/2)\le\log(kt/2)+10^{-10}$. The constant in parentheses after removing $(a/4)\log t$ is at most
$$
 \left(\psi(3/2)-\log\pi-a\log(2\pi)+
             \sum_{k\ge1}a_k\log k+10^{-10}a\right)/4<-1.5 .
$$

## 5. The two certified contradictions

The sum of the real parts on the left of (3), with coefficients $a_k$, is nonnegative term by term after summing over $k$, since $P(t\log n)\ge0$. The estimates give
$$
 a_1[F(d-B)+F(\sigma-d)]-F(-B)
 \le \eta w(0)\left(\frac a4\log U-1.5\right)+10^{-4}. \tag{5}
$$
The executable rational intervals give the opposite strict inequality in both stages.

| Stage | Lower bound on left | Upper bound on right |
|---|---:|---:|
| 1 | 1.008810141 | 0.972094942 |
| 2 | 1.010955979 | 1.003296353 |

To reproduce the table run the companion [Edge272_checks.py](Edge272_checks.py) with Python 3. With $x=\eta u$, the integral for $F(z)$ on $[0,D]$ has integrand $w(x)e^{-zx/\eta}/(1+e^{-a_*x/\eta})$. Direct integration of the defining autocorrelation gives, for $0\le x\le D$ and $y=x\tan\theta$,
$$
 w(x)=\sec^2\theta\left[
 \sec^2\theta\,\frac{D-x}{2}\cos y + D-x
 +\frac{\sin(2\theta-y)}{\sin(2\theta)}
 -2\left(1+\frac{\sin(\theta-y)}{\sin\theta}\right)\right].
$$
For the three real arguments in each row, $|z|/\eta$ and $a_*/\eta$ are at most 160. The exponential and its first two derivatives are bounded by $3,480,76800$ respectively. The logistic factor and derivatives are bounded by $1,40,6400$. With Section 3 these give a second derivative bound $10^6$ for each integrand. The composite trapezoid error on $N=65536$ equal intervals is therefore at most $10^6 D^3/(12N^2)$. The script uses integer intervals at scale $2^{96}$ with outward rounding. Initial sines, cosines and exponentials use degree-60 Taylor sums with a common tail $21\cdot 3^{61}/61!$ at arguments of absolute value below 3. The grid updates use exact addition formulas with interval arithmetic. Logarithms in the bounds use rational range reduction and the positive series for $\operatorname{atanh}$ with a geometric remainder. This proves (2) in the order of the rows.

## 6. Consequence for the determinant

Repeat [HighJets](HighJets.md), Sections 2–4, with $K=\lceil L/j+L^{3/4}\rceil$, $M=2K-4$, $L\ge16$ and $1/j+L^{-1/4}\ge1/272$. Then $u=K/L\ge1/272$. Split the high tail into $H<t\le1.1H$ and $t>1.1H$. In the first range use $\delta(t)=0.49255$ from (2), and in the second use $\delta(t)=1/2-5/(28\log t)$ from the original strip. In each range $e^{\delta(t)L}t^{-2M}$ decreases. For the respective lower endpoints $X=H,1.1H$, the proof of (6) in HighJets now gives two upper bounds each at most
$$
 2\cdot10^5 L^2 (61LX^2)^4\exp\left(
       L[\delta(X)+4u\log(2.313u/X)]\right).
$$
Use the indicated range's own displacement bound at its lower endpoint. Indeed $2\pi/[e(1-13/H)]<2.313$ and $2\cdot272/\pi^2<61$. The exponents in square brackets are below $-1/20000$ at $u=1/272$ and have derivative below $-100$ up to $u=2$. Summing costs at most $\log 2$ in the logarithm. The full log bound is
$$
 262+6\log L-L/20000-100(K-L/272)
 \le -120-4\log L-L/40000.
$$
Here for $L\le4\cdot10^7$ use $K-L/272\ge0.7L^{3/4}$, and above that point use $382+10\log L<L/40000$. Section 4 of HighJets therefore gives (1).

The local estimate excludes the synthetic obstruction in Section 7 of HighJets using an extra property of the actual zeta function. The method is still a bounded range in the integer index. It does not show success at arbitrarily late apertures for unbounded fixed $j$.
