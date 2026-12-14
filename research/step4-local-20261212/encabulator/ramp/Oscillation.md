# Counting sign changes instead of bounding the ramp energy

The [Encabulator ramp](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/discovery/analysis/RAMP.md) can be tested using only the number of alternations of signs of a fixed compact average. This test permits large excursions of either sign. No upper on the size of the excursions is required. The opposite direction supplies an explicit oscillation threshold. The needed upper on the number of alternations remains open.

## 1. One fixed real observable

Write
$$
 G(x)=\sum_{n\le x}\Lambda(n)(x/n-1)-x\log x+(1+\gamma_E)x,\quad
 F(t)=e^{-t/2}G(e^t),\quad
 S(t)=\int F(t+u)\,d\mu(u)
$$
where $\mu$ is the law of the sum of **sixteen** independent uniforms on $[-3/20,3/20]$. Thus $S(t)$ only uses log arguments within $12/5$ of $t$. Write $A_j=2j\log 2$, $B_j=3j\log 2$ and $I_j=[A_j+12/5,B_j-12/5]$, so that every observation lies inside the exact power window. Discard the finitely many empty intervals. Let $Z_j$ be the maximum number of sign alternations of $S$ at increasing points of $I_j$, omitting zero values and using zero for an empty list. We allow an infinite supremum. Put $\Delta=\sup_\rho(\Re\rho-1/2)$ over nontrivial zeta zeros.

**Theorem.** The observable has the following alternatives.

* Under RH we have $Z_j/|I_j|\to\gamma_1/\pi<5$, where $14<\gamma_1<14.2$ is the first positive ordinate.
* If $\Delta>0$ is attained and $\omega$ is the least positive ordinate at that displacement, then $\liminf Z_j/|I_j|\ge\omega/\pi$. Using [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) this exceeds $9\cdot10^{11}$.
* If the supremum is unattained, $Z_j/|I_j|\to+\infty$.

All three conclusions hold also on **any** sequence of intervals moving to the right whose lengths tend to infinity. In particular a bound of $5|I_j|$ at arbitrarily late indices suffices for RH. Section 5 gives a finite rational interval version.

We use the signed formula from [Cofinal](https://github.com/HMarcusWH/zeta-23-lean/blob/35137e965b8f463304a1c39f150bc6beeb76ab4a/research/step4-local-20261212/linkup/Cofinal.md), with one term per distinct site $w=\rho-1/2$ of multiplicity $m_w$. Put $h=3/20$. Then
$$
 S(t)=\sum_w c_w e^{wt}+O(e^{-t/2}),\qquad
 c_w=\frac{m_w}{1/4-w^2}\left(\frac{\sinh(hw)}{hw}\right)^{16}.       \tag{1}
$$
This series and its termwise first derivative are absolutely convergent locally uniformly by zero counting. The elementary remainder is the same average of
$e^{-t/2}(\log(2\pi)-\sum_{k\ge1}e^{-2kt}/(2k(2k+1)))$ and its first derivative is $O(e^{-t/2})$ for large $t$. In particular $|S'(t)|\ll e^{\Delta t}$ for $t\ge4$. Each right site has nonzero coefficient because zeros of $\sinh$ are purely imaginary. Real sites are absent by the alternating series.

## 2. A certified separation of the first pair under RH

For this section assume RH. Count each positive ordinate with multiplicity and write $b_\gamma=(1/4+\gamma^2)^{-1}$. The usual paired Hadamard product gives
$$
 \frac{\xi(s)}{\xi(1)}=\prod_{\gamma>0}(1+b_\gamma s(s-1)).
$$
The first and second logarithmic derivatives at $1$ are $\sum b_\gamma$ and $2\sum b_\gamma-\sum b_\gamma^2$. Expanding the gamma factor and $(s-1)\zeta(s)=1+\gamma_E(s-1)-\gamma_{\mathrm{St},1}(s-1)^2+\cdots$ yields
$$
 \begin{aligned}
 2\sum b_\gamma&=2+\gamma_E-\log(4\pi)<.047,\\
 \sum b_\gamma^2
 &=3+\gamma_E-\log(4\pi)-\pi^2/8+2\gamma_{\mathrm{St},1}+\gamma_E^2
 <.000038 .
 \end{aligned}
$$
For reproducible constants one may take
$.57721566<\gamma_E<.57721567$, $-.07281585<\gamma_{\mathrm{St},1}<-.07281584$. For $f=1/x,(\log x)/x$ respectively, use $N=128$ and
$$
 \sum_{n=1}^N f(n)-\int_1^N f(x)\,dx-\frac{f(N)}2-\frac{f'(N)}{12}
$$
with error at most $2|f'''(N)|/720$. This follows by Euler–Maclaurin on the remaining tail since $f''''\ge0$ there. The limits are the indicated constants by expanding the pole-subtracted zeta sum at one. Rational logarithms can be bounded by the positive atanh series and geometric tail in the Encabulator, with $3.1415926535<\pi<3.1415926536$.

The line bracket in [Pair §1](https://github.com/HMarcusWH/zeta-23-lean/blob/35137e965b8f463304a1c39f150bc6beeb76ab4a/research/step4-local-20261212/local/proofs/Pair.md) supplies an ordinate $\gamma_1$ between $14$ and $14.2$. Another positive ordinate through $16$, even a repeat, is excluded since
$$
 (1/4+14.2^2)^{-2}+(1/4+16^2)^{-2}>.000038 .
$$
Thus the named pair is first and simple. The sinc multiplier $\sin(h\gamma)/(h\gamma)$ exceeds $.39$ at $\gamma_1$ and has modulus below $.29$ for every $\gamma>16$. Indeed sinc decreases through its first positive lobe, and for $x\ge\pi$ use $(x-\pi)/x$ up to $4$, then $1/x$. The endpoint inequalities follow by the alternating sine Taylor series at $2.13$ and $2.4$.

Consequently $S(t)=A\cos(\gamma_1t)+E(t)$ with $A=2b_{\gamma_1}\operatorname{sinc}(h\gamma_1)^{16}$. The remaining spectral part has relative size at most
$$
 \frac{.047(1/4+14.2^2)}2\, (.29/.39)^{16}<.05
$$
and relative derivative size, in units of $A\gamma_1$, at most
$$
 \frac{.047(1/4+14.2^2)}{2\cdot14\cdot h\cdot.29}\, (.29/.39)^{16}<.08,
$$
using $|\gamma\operatorname{sinc}(h\gamma)|\le1/h$. The elementary correction tends to zero with its derivative. For late $t$ both relative errors are below $.1$. Outside $|\cos(\gamma_1t)|\le1/4$ the sign agrees with the cosine. On every component of that set the derivative has constant sign and magnitude greater than $.8 A\gamma_1$. There is exactly one crossing on each full component, giving the first alternative.

## 3. If an extremal displacement is attained

Assume $\Delta>0$ is attained. By absolute summability and dominated convergence,
$$
 e^{-\Delta t}S(t)=P(t)+o(1),\qquad
 P(t)=\sum_{\Re w=\Delta}c_we^{i(\Im w)t}.
$$
The error tends to zero uniformly on every sufficiently late half-line, even in the absence of a displacement gap. The real series $P$ has a lowest positive frequency $\omega$ with nonzero coefficient. To control its signs without assuming linear independence or a spacing law, take a fixed large integer $r$ and define
$$
 P_r(t)=\sum_{\Re w=\Delta} c_w(i\Im w)^{-r}e^{i(\Im w)t}.
$$
Then $P_r^{(r)}=P$ by absolute convergence. After multiplication by $\omega^r$, the total absolute contribution of all higher frequencies tends to zero as $r\to\infty$ by dominated convergence. Fix $r$ for which the first pair dominates with a strict positive margin.

The extrema of that pair have spacing $\pi/\omega$. On any interval of fixed length $L$ they supply at least $\lfloor L\omega/\pi\rfloor$ points with alternating signs of $P_r$ and absolute value bounded below by some $b>0$ independent of the translation. By the mean-value theorem, $P_r'$ has alternating signs between consecutive points with absolute value at least $2b/L$. Repeating $r$ times costs at most $r$ points. Thus $P$ has at least $\lfloor L\omega/\pi\rfloor-r$ alternating points of magnitude at least $b(2/L)^r$. This bound is fixed before moving the interval to infinity. The same signs survive for $e^{-\Delta t}S(t)$ on every sufficiently late interval of that length, with at least half the margin.

Tile a long interval by consecutive length-$L$ blocks. The alternations inside the separate blocks add, with at most a shared endpoint. Divide by the total length and send $L$ to infinity after taking the lower limit in the starting point and interval length. This proves the claimed lower density.

## 4. If there is no extremal site

Then $\Delta>0$ by reflection. For $0<c<\Delta$ let $\mathcal Z_c$ contain the distinct sites $\delta+i\gamma$ with $\delta>c$ and $\gamma>0$. [Ingham's density bound, equation (2)](https://arxiv.org/pdf/2507.15184#page=1) gives
$$
 \#\{w\in\mathcal Z_c:\gamma\le T\}
 \ll_c T^{3(1/2-c)/(3/2-c)}\log^5 T .
$$
The exponent is less than one. Therefore
$$
 D_c=\sum_{w\in\mathcal Z_c}\frac{\pi}{\gamma}<\infty,\qquad
                         D_c\longrightarrow0\quad(c\uparrow\Delta)
$$
by dominated convergence, since no site attains $\Delta$.

Fix an arbitrarily small length $L>0$. Choose $c$ as close as desired to $\Delta$ with $3D_c<L$. Select a site $w_*=\delta_*+i\gamma_*$ in $\mathcal Z_c$ of smallest ordinate. For each other site $w=\delta+i\gamma$ in this set put $d_w=\pi/\gamma$ and use the two-point probability
$$
             \nu_w=\frac{e^{\delta d_w}\delta_0+\delta_{d_w}}{1+e^{\delta d_w}},
$$
where the delta subscripts denote unit masses. Its transform $\int e^{zu}d\nu_w(u)$ vanishes at $w$ and its conjugate. It is nonzero at $w_*$, since vanishing would require $\delta_*=\delta$ and $\gamma_*/\gamma$ an odd integer, forcing the identical site. Convolve these probabilities over all other sites. The nonnegative independent shifts have sum bounded by $D_c$, so the resulting probability $\nu$ exists on $[0,D_c]$. Its transform at $w_*$ is nonzero since the factors differ from one by $O_{w_*}(d_w)$ with finite sum.

Applying this fixed convolution to (1) leaves
$$
 \int S(t+u)d\nu(u)=A_*e^{\delta_*t}\cos(\gamma_* t+\phi)+O_c(e^{ct}),
 \qquad A_*>0 .
$$
The uniform error uses absolute summability for the remaining sites. Every interval $[T,T+L-D_c]$ contains a complete period since $2\pi/\gamma_*\le2D_c$. At its two cosine extrema the averages have opposite signs and magnitude $\gg_L e^{\delta_*T}$ for large $T$. Positivity of the measure gives actual points of both signs of that magnitude in $[T,T+L]$. The implicit constants can depend on the fixed choice of $c$.

Tiling by length-$L$ intervals gives lower density at least $1/L$, and $L$ was arbitrary. This proves the third alternative. It also shows how failure of attainment gives more local information than the original power-window estimate.

## 5. A finite sign list with no exact zero decisions

Fix any $\alpha>0$. Put $h_j=2^{-\lceil \alpha j\rceil}$. Use the mesh starting at the left endpoint of $I_j$ with step $h_j$, through the last mesh point in $I_j$. Enclose the value of $S$ at each point to interval width at most $h_j^2$. Record the sign for intervals excluding zero and permit either sign at any other point. Count adjacent changes after assigning signs. The three alternatives hold for **every** assignment, so the maximum or minimum over assignments gives the same test. In particular a finite computation never needs to decide whether an expression involving Euler's constant is exactly zero.

In the line case, for large $j$ the relative margins in §2 imply all ambiguity is inside the monotonic crossing components. There can be at most one ambiguous mesh point per component since successive values there differ by at least $.8 A\gamma_1 h_j$. All fixed signs on either side of such a point have the forced order. Each full interior crossing gives exactly one change, with bounded losses or additions at the ends. In the attained off-line case, use the points of §3 on each fixed block. The derivative of $e^{-\Delta t}S(t)$ is bounded, so the signs survive rounding the points to the mesh and the growing absolute margins force their assigned signs. One may tile the interval starting and ending at mesh points by blocks of length between $L$ and $L+h_j$, using $L+1$ for the margin estimate. The same argument applies to §4 after choosing $c$ with $3D_c<L$ and $\Delta-c<\alpha/4$. On a block starting at $T\le3j\log2$ the error from moving a point to the mesh is $O_L(h_j e^{\Delta T})=o(e^{\delta_*T})$. Both signs are forced on every late block. Alternating points remain in order after rounding since opposite signs cannot round to the same point.

To see finite evaluability, the convolution density is a piecewise polynomial of degree $15$ on fixed rational knots. For each individual term of the finite prime sum one integrates exponential polynomials, cutting at its single threshold $u=\log n-t$. One can equivalently use interval quadrature on the unsplit expression with $(e^{t+u}/n-1)_+$, which is Lipschitz on the compact integration interval with a computable bound. Include all integers up to $2^{3j}$. Certified logarithm and Euler constant bounds with increasing precision suffice, together with the exponential series. This does not claim that the current finite checker implements this new observable or that the prime enumeration is economical.

## 6. Consequence for the present cell verifier

The existing [ramp.py](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/e4eb516643ceeae2cd2cce9cced053bfd22baafe/companions/discovery/analysis/ramp.py) requires a positive lower bound at both endpoints of every complete event cell. The three alternatives above exhaust all possibilities unconditionally. In each case there is a fixed $L$ such that every late interval of length $L$ has both signs of $S$. Since the averaging law is positive and compactly supported, every late log interval of length $L+24/5$ has both signs of $G(e^t)$. Equivalently there is a fixed $C>1$ such that every sufficiently late $[X,CX]$ has both signs of the actual ramp.

On a complete prime-power cell, $G(x)=x(A-\log x)-B$ is concave. A negative value forces at least one negative endpoint. Thus merely enlarging the numerical endpoint limit, even with arbitrarily precise interval arithmetic, must eventually fail the existing endpoint gate on **every** power window. Handling signed cells is essential. This obstruction is independent of the still missing upper on sign alternations.

## 7. Exact finite check at the first sign failure

There is a concrete obstruction well before large asymptotic scales. The first prime-power event with negative value is $21319$. With outward rounding,
$$
 \begin{aligned}
 .00357657321828807996&\le G(21317)\le .00357657321828807997,\\
 .00172585330232581974&\le G(21318)\le .00172585330232581975,\\
 -.00017177532929300947&\le G(21319)\le -.00017177532929300946 .
 \end{aligned}
$$
All $2459$ earlier prime-power events have positive lower bounds and $G(1)>0$. Concavity between events shows that $21319$ is also the first integer with negative value. The first real crossing lies strictly between $21318$ and $21319$. The first binary power window reaching it has $j=5$.

The companion [checks.py](checks.py) handles cells of either sign and crossings. Write $D=A-\log x$ on a cell with $G=xD-B$. For a subinterval $[l,r]$ the second derivative is $-1/x$ on its interior. Endpoint lower bounds prove positivity when both are nonnegative. Otherwise a simultaneous upper bound on the function, using the one-sided slopes inside the cell, is
$$
 U=\min\{G(l)+(r-l)[G'(l+)]_+,\ G(r)+(r-l)[-G'(r-)]_+\}.
$$
Each entry follows by maximizing a tangent. Outward upper bounds suffice. If $U\le0$ both masses vanish. If the sign remains unresolved, bisect or bound the entire remaining mass between zero and $[U]_+^p(1/l-1/r)$ for $p=1,2$. This works at a zero even without an equality decision. A depth cap affects precision only. On positive subintervals use the two primitives $B/x-D^2/2$ and $x(D^2+2D+2)+BD^2-B^2/x$ from the upstream profile. The logarithm and Euler constant routines use its 40-term series, digamma remainder and $2^{-136}$ grid, extended to rational arguments and with an extra outward rounding of the cumulative slope.

For $J_p=\int_{2^{2j}}^{2^{3j}}[G(x)]_+^p\,dx/x^2$, the new enclosures after the supported prefix are as follows.

| $j$ | $2^jJ_1$ | $J_2/j$ |
|---|---|---|
| 3 | $[.2005760542977698,.2005760542977699]$ | $[.0153755529440487,.0153755529440488]$ |
| 4 | $[.1073415756449789,.1073415756449790]$ | $[.0031263267608689,.0031263267608690]$ |
| 5 | $[.0559569581645430,.0559569581645431]$ | $[.0006977479480004,.0006977479480005]$ |

Run **python -B checks.py** for the standalone exact calculation. For the source comparison append **--analysis /path/to/companions/discovery/analysis** from the pinned Encabulator checkout. The comparison checks the SHA-256 of the original Python source, compares its prime powers with the sieve, matches Euler and log intervals, checks the original four finite moment enclosures for overlap, and confirms that the unchanged positive-cell test rejects the mixed cell. The comparison output reports 3404 positive leaves, 264 negative leaves and three with both masses bounded without deciding their signs. The original validator remains limited to $125$. The additional windows use this companion calculation.

The finite checks also verify the scalar margins in §2 by rational series, using the Machin identity for $\pi$. The input line bracket and high verification are the cited separate results. No claim is made of a Lean check, implementation of the mesh in §5, or verification of the asymptotic sign-count upper.
