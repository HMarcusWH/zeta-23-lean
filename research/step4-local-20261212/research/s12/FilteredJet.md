# Removing the all-height twist condition from a single arithmetic comparison

**S1/S2 alternative and a selected S34+ comparison · 12 December 2026**

The earlier single-jet test at a peak of the signed prime error detects two things. The full selected condition entails the generalized Riemann hypothesis for the characters modulo 18480 and a further all-height strip assertion for a sequence of quadratic twists. Sections 1–6 give a finite choice of a different jet that removes the second assertion. Section 7 gives a separate selector whose remaining geometric upper is equivalent to RH for the Riemann zeta function alone. Both procedures convolve the source and then select an actual point of the original unsmoothed prime error. For each fixed tolerance the kernels are positive for sufficiently large eligible primes.

The paper argument proves cancellation of the twisted terms in the convolution, an unconditional centering estimate (11), and the exact rates of the selected original values. The arithmetic bound on the selected price remains open. The argument does not supply the literal S1 or S2 estimates for the entire original function.

## 1. Statement

Let $M=18480$, $N=\varphi(M)=3840$, $A=1/N$, and $d\equiv9239\bmod M$ prime. Let $\eta(n)=(n/d)$. Use the original [prime error](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/PrimeError.lean), with the constant $C_d=\Re\,\mathrm{logDerivMean}(d,M,1)$, including its subtraction of $A$.
$$
 \lambda(n)=\mathbf1_{n\equiv1\bmod M}\Lambda(n)(1-\eta(n)),\qquad
 B(x)=\sum_{n\le x}\lambda(n)(1/n-1/x)-A\log x,\qquad
 R_d(x)=B(x)-C_d .
$$

Choose an integer $j\ge4$. Set
$$
 b=\tfrac12+1/j,\quad a=\tfrac12+1/(2j),\quad
 a_0=\tfrac12+1/(4j),\quad \theta=1/(2j).
$$
Choose $d$ with the fixed-rectangle avoidance of all twisted characters at $(a_0,j)$, including both boundaries. This permits arbitrarily large $d$ by the project's [fixed-rectangle count](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/Step4Compression/Weighted/S1/BadDensity.lean) and the prime number theorem for this fixed progression. Keep $j,d$ fixed before the horizon.

Let
$$
 G(s)=\prod_{\xi\bmod M} L(s,\xi\eta),\qquad
 H_d=\sup\Big(\{b\}\cup\{\Re\rho:\ 0<\Re\rho<1,\quad \prod_{\xi\bmod M}L(\rho,\xi)=0,\ G(\rho)\ne0\}\Big).
$$
The condition $G(\rho)\ne0$ excludes a shared site even when the orders differ. A single fixed unshared untwisted right zero suffices for detection.

**Theorem.** For $X=2^h$ with $h\to\infty$ integral, the finite rule in §3 chooses an integer $z\in[X,hX]$ using $d,j$ and finite arithmetic, without $C_d$ or any zero data. It satisfies
$$
 \lim_{h\to\infty}
 \frac{\log\big(z^{b-1}+[R_d(z)]_+\big)}{\log z}=H_d-1. \tag{1}
$$
If $H_d=b$, in fact $[R_d(z)]_+\ll_{j,d} X^{b-1}\ll z^{b-1}(\log z)^{1-b}$. On an interval of radius $\sqrt z$ the same rate and bound hold uniformly. Consequently the following condition is equivalent to GRH for all characters modulo $M$.

* For arbitrarily large $j$, choose one eligible $d$ as above. For arbitrarily large $h$ at these fixed $j,d$, obtain $R_d(z)\le z^{b-1+o(1)}$.

To check the reverse implication, any untwisted right zero lies in the prescribed closed rectangle for all sufficiently large $j$ and has real part strictly greater than $b$. Avoidance makes it unshared. Formula (1) would then contradict the proposed upper. Reflection gives the conclusion. Conversely, under this untwisted GRH every eligible $d$ works, regardless of high twisted zeros. The untwisted family contains the principal character, so the criterion implies RH. Section 6 gives the corresponding condition on a single actual geometric price.

## 2. A nonnegative kernel made from the twisted product

All characters $\xi\eta$ are nonprincipal, so $G$ is entire. The product is real on the real axis. It is positive on $[a,\infty)$ by avoidance, nonvanishing at one and its positive Euler product above one. Define $c(n)$ by the absolutely convergent expansion $G(s)=\sum c(n)n^{-s}$ for $\Re s>1$. These are integers. At $p\nmid Md$, write $f_p$ for the order of $p$ modulo $M$. The Euler factor is
$$
 (1-\eta(p)^{f_p}p^{-f_p s})^{-N/f_p}.
$$
Indeed evaluation at $p$ maps the character group onto the $f_p$th roots of unity with equal fibers. The factors at primes dividing $Md$ are 1.

Fix $m=\max(N+6,\lceil\log_2(d+1)\rceil^3)$ and put, for $v\ge0$,
$$
 K(v)=\frac{e^{av}}{(m-1)!}
       \sum_{n\le e^v}c(n)n^{-a}(v-\log n)^{m-1}. \tag{2}
$$
Then for fixed data $K(v)=O_{d,j}((1+v)^{m-1}e^{av})$ and
$$
 \int_0^\infty e^{-sv}K(v)\,dv=\frac{G(s)}{(s-a)^m}
 \quad(\Re s>a). \tag{3}
$$
For each fixed $j$, $K(v)>0$ for every $v>0$ for every sufficiently large eligible $d$. No effective threshold for $d$ is needed for (1).

**Transform and growth.** A character sum of $\xi\eta$ over a prefix is bounded by $Md$ by periodicity. Partial summation gives $|L(s,\xi\eta)|\ll_{a_0} Md(1+|s|)$ for $\Re s\ge a_0$. Thus on bounded real strips in this half-plane, $G(s)\ll_{j,M} d^N(1+|\Im s|)^N$. On a vertical line to the right of one, termwise inversion of $G(s)/(s-a)^m$ gives (2) by the elementary gamma integral and Fourier inversion. Move this line to $\Re s=a+r$ for any $r>0$. Horizontal integrals vanish by the polynomial bound and $m>N+2$. With $r=1/v$ for $v\ge1$, the change $\Im s=ry$ and the integrable majorant $(1+|y|)^N(1+y^2)^{-m/2}$ give the stated growth. The identity on $\Re s>1$ continues to $\Re s>a$ by absolute convergence there.

**Uniform positivity.** Here $r=m/v$, $v>0$. Compare the same inverse integral with the one for $G=1$. The ratio of $K(v)$ to $e^{av}v^{m-1}/(m-1)!$ is
$$
 \frac{\int_{\mathbb R}G(a+r+iry)e^{imy}(1+iy)^{-m}\,dy}
 {I_m},\qquad
 I_m=\frac{2\pi e^{-m}m^{m-1}}{(m-1)!}\asymp m^{-1/2}. \tag{4}
$$
The denominator follows by Fourier inversion of the gamma density and Stirling's formula.

For some $\delta_j>0$, uniformly for $r>0$ and $|y|\le\delta_j$,
$$
 \left|\frac{G(a+r+iry)}{G(a+r)}-1\right|
 \le C_j(\log d)|y|\exp(C_j(\log d)|y|). \tag{5}
$$
For $0<r\le2$, take the disk centered at 3 of radius $3-a_0$. It is zero-free by avoidance since $3-a_0<j$, and by the absence of zeros on and to the right of 1. An Euler-series logarithm at 3 is bounded independently of $d$. The preceding growth bound controls its real part from above by $O_j(\log d)$ throughout the disk. Borel–Carathéodory and Cauchy's derivative estimate on nested smaller disks give $|\log G|+|G'/G|\ll_j\log d$ on the indicated segments for small enough $\delta_j$. This also gives $G(a+r)\ge d^{-C_j}$ there. For $r\ge2$ the Euler expansion gives a positive uniform lower bound on $G(a+r)$, a uniform bound on the entire vertical line, and $r|G'/G|\ll_M1$ there by absolute convergence with exponential decay in $r$. Integration proves (5).

Take $\delta_j\le1$. On its interval $(1+y^2)^{-m/2}\le e^{-my^2/4}$. The integral of the right side of (5) with this Gaussian weight is $O_j((\log d)/m)$ by setting $t=\sqrt m\,y$, since $\log d/\sqrt m\to0$. On $|y|>\delta_j$, the ratio minus 1 is at most $O_j(d^{C_j}(1+|y|)^N)$ by the same bounds. Its weighted integral is $O_j(d^{C_j}e^{-c_jm})$, by reserving the power $(1+y^2)^{-(N+2)/2}$ for integration. After division by $I_m$ the total relative error compared with $G(a+r)$ is $o_j(1)$ as $d\to\infty$, uniformly in $v$. The ratio in (4) is real. This proves strict positivity as asserted.

## 3. Finite selection without the centering term

Put $V=(1-\theta)\log X$ and
$$
 H_X^K=\int_0^V K(v)e^{-v}\,dv,\qquad
 D_X=\max(X^{-1},H_X^K),\qquad
 B_X^K(x)=D_X^{-1}\int_0^V K(v)e^{-v} B(xe^{-v})\,dv .
$$
By (3), $H_X^K\to G(1)/(1-a)^m>0$. Eventually $D_X=H_X^K$ even for an eligible $d$ below the positivity threshold. The use of a floor makes the calculation well-defined at every finite stage. The proof of (1) also works with any fixed $m>N+2$, using absolute integrability of the kernel at the normalized weight. The larger stated order gives a nonnegative averaging kernel for the large eligible primes.

At each integer $n\in[X,hX]$ compute both $B(n)$ and $B_X^K(n)$ to absolute error $\le X^{-2}$. Let $P$ be the largest computed value of $B_X^K(n)$. Select as $z$ an integer minimizing the distance of its computed $B(n)$ to $P$. Ties may use the first index. This is finite. For instance, split the integrals at the points $\log l$ of (2) and $\log(n/l)$ of the prime ramp within the integration range. On each part the integrands are sums of polynomials times real exponentials. The split points are logs of rational or positive algebraic numbers. One can use rational enclosures for evaluation, with the denominator bounded below by the specified floor. The smallest ramp argument is $X^\theta$ and the largest is $hX$. No computation of an infinite transform, a zero or a centering constant is needed. There is no claim of low bit complexity.

For late $X$ put $R_X^K=B_X^K-C_d$. This is precisely the normalized integral with $R_d$ in place of $B$. Write
$$
 M_X=\max_n R_d(n),\qquad m_X=\min_n R_d(n),\qquad P_X=\max_n R_X^K(n)
$$
over the same integer list. Then
$$
 \min(M_X,P_X)-O(X^{-1})\le R_d(z)\le
 \max(m_X,P_X)+O(X^{-1}). \tag{6}
$$
Indeed $R_d(e^t)$ is Lipschitz with an absolute constant for $t\ge0$. Between breakpoints its derivative is $e^{-t}\sum_{l\le e^t}\lambda(l)-A=O(1)$ by Chebyshev and the function is continuous. Successive list values differ by $O(X^{-1})$. Thus the projection of $P_X$ onto $[m_X,M_X]$ can be approached to within $O(X^{-1})$ in that list. Distances relative to the computed values differ by at most $2X^{-2}$ from exact distances, because the centers cancel. This proves (6). The same Lipschitz estimate holds for $R_X^K(e^t)$ on this interval, using $\int_0^\infty e^{-v}|K(v)|dv<\infty$ and the positive limiting denominator.

## 4. Cancellation without an all-height twist hypothesis

For a distinct site $\rho$ in the open critical strip, write $U(\rho)$ and $V_d(\rho)$ for the total untwisted and twisted orders. The input is the signed formula, §§2–3 (not included), also [Continuation, S12 (3)](../../advances/study/continuation/S12.md),
$$
 R_d(x)=\frac{C_d+\log d-A\log x}{x}
       +\sum_\rho r_\rho x^{\rho-1},\qquad
 r_\rho=\frac{A(U(\rho)-V_d(\rho))}{\rho(1-\rho)},\qquad
 \sum_\rho |r_\rho|<\infty .
$$
Zeros with equal orders have coefficient zero. Let $c$ be strictly between $a+\theta(1-a)$ and $b$, possible by the choices in §1. Uniformly for $X\le x\le hX$,
$$
 D_X R_X^K(x)=
 \sum_{\substack{\Re\rho>c\\ U(\rho)>0,\ G(\rho)\ne0}}
 \frac{A U(\rho)}{\rho(1-\rho)}\,
 \frac{G(\rho)}{(\rho-a)^m} x^{\rho-1}
 +O_{d,j}(X^{c-1}). \tag{7}
$$
In fact the elementary term and all sites with real part at most $c$ are bounded by $O_d(y^{c-1})$ at $y=xe^{-v}$. Their integral costs $O_{d,j}(X^{c-1})$ by (3)'s absolute convergence. On each remaining site use (3), extending the integral to infinity. The truncation error at $\sigma=\Re\rho>c$, before the coefficient, is
$$
 \ll_{d,j} X^{\sigma-1}(1+V)^{m-1}e^{-(\sigma-a)V}
 \le (1+V)^{m-1} X^{a+\theta(1-a)-1}
 =o_{d,j}(X^{c-1}).
$$
The bound is uniform because $\sigma-a\ge c-a>0$. The coefficient sum thus controls the discarded terms. The full integral is zero at **every** twist zero with $\sigma>c$, regardless of height or multiplicity. On a shared site the entire contribution vanishes. The surviving coefficients are absolutely summable by $\int_0^\infty |K(v)|e^{-cv}dv<\infty$ and positive on real sites by positivity of $G$ there. This is the actual cancellation step. It applies to the convolved source only.


## 5. Proof of the selected exponent

We record the local sign argument explicitly. Consider a real series
$$
 f_X(x)=\sum_{\Re\rho>u} b_\rho x^{\rho-1}+O(X^{u-1}),\qquad X\le x\le hX,\qquad
 1/2<u<1,\quad \sum |b_\rho|<\infty .
$$
Use a fixed $d$ and zeros of the two finite families. Assume continuous functions, conjugation symmetry, nonzero coefficients and positive real-site coefficients. For each fixed site $\rho_*$ of real part $\sigma>u$, there is a constant $L_*>0$ such that
$$
 \max_{X\le x\le e^{L_*}X}f_X(x)\gg X^{\sigma-1}
 \quad\text{for all sufficiently large }X. \tag{8}
$$

To see this, the [Iwaniec–Kowalski density theorem, 10.4, (10.72)–(10.73), p. 261](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/ik_chapter_10.pdf#page=12) at fixed conductor, $k=1$, bounds the number of sites above $u$ up to absolute ordinate $T$ by
$$
 O_{d,u,\epsilon}\!\left(T^{D(u)+\epsilon}\right),\qquad
 D(u)=(1-u)\max\left(2,\min\left(\frac3{2-u},\frac3{3u-1}\right)\right)<1.
$$
One may use a slightly smaller $u>1/2$ in the reference. The primitive conductors divide $Md$, and Euler factors removed at finite primes introduce no zeros in this strip. Dyadic summation gives $\sum 1/|\Im\rho|<\infty$ over the nonreal sites in this series.

For every non-target nonreal conjugate pair $\lambda=\delta+i\gamma,\bar\lambda$ with $\gamma>0$, use the probability on $-v,0,v$ with weights proportional to
$$
 e^{(\delta-1)v},\qquad -2\cos(\gamma v),\qquad e^{-(\delta-1)v},
 \qquad 2\pi/3<\gamma v<5\pi/6 .
$$
For a complex target retain both it and its conjugate. The multiplier on $x^{w-1}$ under logarithmic shifts is
$$
 \frac{\cosh((w-\delta)v)-\cos(\gamma v)}
      {\cosh((\delta-1)v)-\cos(\gamma v)} .
$$
It kills the indicated pair. Choose the angle to avoid vanishing at the fixed target. The prohibited equalities require equal real parts and $\Im(\rho_*)v=\pm\gamma v+2\pi n$, which cannot hold identically for a different pair. Total support radii are summable. The random sum of the independent shifts therefore lies in a fixed bounded interval $[-L,L]$, and the target multipliers differ from 1 by $O_{\rho_*}(v^2)$ for small $v$. Their product has nonzero modulus. All real sites retain positive coefficients. Interchange with the series is valid by absolute summability and bounded shifts. With the center between $\log X+L$ and $\log X+L+2\pi/|\Im\rho_*|$ a complex target can be made positive at full amplitude after this averaging. For a real target take the left endpoint. Taking $L_*$ sufficiently large gives (8). This uses the positive shift construction from [Continuation, Grid §1](../../advances/study/continuation/Grid.md). In the absence of real sites above $u$ it applies to both signs.

Apply (8) to the raw error and (7), taking $u=c$ and absorbing all lower sites and elementary terms into the remainder. Passing to the integer list costs only $O_{d,j}(X^{-1})$ by §3. Every target site of (7) to the right of $b$ occurs in both series. Raw real sites there have positive residue by avoidance. Therefore for each of those sites $M_X,P_X\gg X^{\sigma-1}$, since $D_X$ has positive finite limit. Formula (6) gives the same lower bound for $R_d(z)$. Taking the supremum gives the lower rate when $H_d>b$. At $H_d=b$ the additive baseline in (1) suffices.

For the upper bound, (7) gives $P_X\ll X^{H_d-1}$. If the raw series has no sites farther right than $H_d$, the entire raw error on $[X,hX]$ is $O(X^{H_d-1})$. Otherwise choose $u$ strictly between $H_d$ and some such site's real part. There are no real raw sites right of $u$, since avoidance would make each one an unshared untwisted site. Absorb the sites at or left of $u$ into $O(X^{u-1})$ and apply (8) to $-R_d$. This proves $m_X<0$ eventually. Thus (6) always gives $[R_d(z)]_+\ll X^{H_d-1}$. This keeps a possible logarithmic loss when expressed at $z$ instead of $X$. Since $\log z/\log X\to1$, the asserted root limit follows. By the Lipschitz bound, $|R_d(y)-R_d(z)|=O(z^{-1/2})$ for $|y-z|\le\sqrt z$, which preserves this rate since $b>1/2$.

## 6. What the selected geometric price must do

Use the construction of [Step 4 Advances, Peak §§2–3](../../advances/proofs/Peak.md) with the following change in interval. Split $[z-\sqrt z,z+\sqrt z]$ at the powers of two and fifth roots of powers of three. Each sequence has at most one break for large $z$. Choose a longest closed piece $I$, which has length at least $2\sqrt z/3$. It has a common dyadic block $[V_0,2V_0]$ and one common $r=3^\ell\in[x^5,3x^5]$. All lengths here are in the unscaled variable $x$.

For clarity, let $m_0$ be the least power of two at least $\sqrt{2V_0}$ and use the Rebase sphere with $s=22\log_2 m_0$. Thus $m_0\asymp\sqrt z$ and $N_1=V_0^{11+o(1)}$. Put $T_V=10^6\log V_0$, $L=(10^6\log(2V_0))^{12}$ and take the two nominal denominators
$$
 b_1=N_1\lceil e^L/N_1\rceil,\qquad
 b_2=N_1\lceil 2V_0 b_1 e^{-T_V^2}/N_1\rceil .
$$
For any multiple $a_1$ of $N_1$ with $x=a_1/b_1\in I$, use $u=\log(a_1/b_2)$. There are $\gg b_1\sqrt z/N_1$ such integers. As in Peak, $T_x=10^6\log x$ satisfies $T_x^{12}\le\log b_1\le x^{1/100}$, $u\le T_V^2\le T_x^2$, and $u/T_x^2\to1$ uniformly. The nominal rounding is exact by divisibility. The common weights and scale bounds only use the two cells and the large scale, so they persist on this shorter interval. Jet degrees vary, and the geometric objects at different degrees need not be identified.

With $A_I=\#\mathrm{tops}/\#\mathrm{thick}$, $f=3840\,\#\mathrm{tops}$, and the actual price $P_{a_1}=m_0\,\mathrm{remainder}/(f a_1)$, the [M50 identity](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/Research/Step4Compression/Continuation/M50PaidResidual.lean#L72-L98) gives
$$
 \frac{3840 A_I}{m_0} P_{a_1}
 =R_d(x)-R_d(e^u)+A_I R_{d,1}(e^u)
 =R_d(z)+O_{d,j}(z^{-1/2}). \tag{9}
$$
This uses the original [Rebase and GWIN calculations](../../advances/study/continuation/Rebase.md), in particular $1\le A_I=z^{o(1)}$ and the absolute second-scale error bound at these $u$. They are inputs to this application only.

Equation (9) holds uniformly for each degree and hence for any probability mean $\bar P$ on the indicated degrees. The factor $m_0/(3840 A_I)=z^{1/2+o(1)}$ gives
$$
 \lim_{h\to\infty}\max\!\left(b-\tfrac12,\frac{\log(1+[\bar P]_+)}{\log z}\right)
   =H_d-\tfrac12. \tag{10}
$$
Consequently one upper $\bar P\le z^{1/j+o(1)}$ at arbitrarily late searches for each of an unbounded set of $j$, with one eligible $d$ fixed for each $j$, is equivalent to untwisted GRH. One may take a single eligible degree at every search. This implication uses no estimate for the actual price outside these selected comparisons.

The earlier peak criterion retains the best all-height twisted abscissa assertion in [Prime §5](../../advances/proofs/Prime.md). Here the original signed error can have large oscillations from unmatched twists, but at the prescribed points those oscillations no longer force a large positive exponent. There is no estimate on the price from the analytic construction alone. Establishing that estimate by an independent arithmetic argument remains the obstruction.


## 7. A single-jet criterion requiring only RH

There is a second choice of the test point. It also removes the requirement on nonprincipal untwisted characters. It uses a finite sum over unrestricted prime powers as a selection statistic. No estimate on that statistic is assumed in the selection. Its size, or an arithmetic bound on the selected price, remains as hard as RH in the precise sense below.

### 7.1. A finite center with a small deterministic error

Use the same $j,d,X,V$ and $a,a_0,b,c$. Set
$$
 Z_M(s)=\prod_{\xi\bmod M} L(s,\xi),\qquad
 G_0(s)=(s-1)Z_M(s)G(s),\qquad
 m'= \max(2N+8,\lceil\log_2(d+1)\rceil^3).
$$
The pole of the principal character at one is removed, and $G_0(1)>0$ by nonvanishing at one and real positivity to its right. Write the Dirichlet series of $Z_M G$ above one as $\sum e(n)n^{-s}$. The coefficients are explicitly computable nonnegative integers. At $p\nmid Md$ the two Euler factors combine to $(1-p^{-f_p s})^{-2N/f_p}$ if $\eta(p)^{f_p}=1$, and $(1-p^{-2f_p s})^{-N/f_p}$ otherwise. At $d$ only the untwisted factor occurs. At $p\mid M$ both are 1.

Let $K_r^e$ be the right side of (2) with $e(n)$ and order $r$. Put
$$
 K_0=K_{m'-1}^e+(a-1)K_{m'}^e.
$$
The two terms are used together. On $\Re s>1$ their transform is
$$
 Z_M(s)G(s)\left[(s-a)^{1-m'}+(a-1)(s-a)^{-m'}\right]
 =\frac{G_0(s)}{(s-a)^{m'}}.
$$
On $\Re s\ge a_0$ in a bounded real strip, $G_0(s)\ll_{j,M} d^N(1+|\Im s|)^{2N+1}$. For the principal term use $\zeta(s)=s/(s-1)-s\int_1^\infty \{x\}x^{-s-1}\,dx$ and the finitely many deleted Euler factors. The remaining terms use periodicity. The line shift of §2 on the combined transform now gives (3) and its growth estimate with $G_0,m',K_0$ substituted.

For this section use the published finite verification [D. J. Platt, Theorem 7.1, p. 14](https://arxiv.org/pdf/1305.3087#page=14) only to exclude real zeros of the nonprincipal characters modulo $M$ in $(1/2,1)$. Their primitive conductors divide $18480<400000$ and the omitted factors do not vanish on this interval. For $\zeta$ the alternating series gives the same real exclusion. This does not assume any all-height GRH. Together with avoidance this also makes $G_0$ positive on $[a,\infty)$. In fact $K_0(v)>0$ for all $v>0$ for sufficiently large eligible $d$ at fixed $j$. For $r\le2$ the proof of (5) for $G$ applies to $G_0$ by multiplying by the fixed entire factor $(s-1)Z_M(s)$, nonvanishing on a small neighborhood of $[a,a+2]$. For $r\ge2$ that factor introduces at most $O_j(1+|y|)$ in the ratio and a bounded additional logarithmic derivative after multiplication by $r$. Thus the Gaussian and tail estimates apply with the larger degree. This positivity is useful for the averaging interpretation only.

Calculate $\widehat C_X$ by replacing $K$ with $K_0$ in the definition of $B_X^K(X)$, including its normalization and floor. For every fixed eligible $d$ the denominator tends to $G_0(1)/(1-a)^{m'}>0$. The entire sum on the right of (7) now vanishes since $G_0$ vanishes at every nontrivial site. Therefore
$$
 \boxed{|\widehat C_X-C_d|\ll_{d,j} X^{c-1},\qquad c<b.} \tag{11}
$$
This is an unconditional estimate for a weighted mean of the original error. It uses $B(y)$ only for $X^\theta\le y\le X$. It is a signed mean, and permits cancellation of large values of both signs. The positive-part energy does not follow.

### 7.2. A finite statistic and an ordinary limit

Put
$$
 w(v)=\begin{cases}
  2-2/v&1\le v\le2,\\
  4/v-1&2<v\le4,\\
  0&\text{otherwise},
 \end{cases}
 \qquad
 W(x)=2\log 2-\frac1x\sum_{x<n\le4x}\Lambda(n)w(n/x).
$$
For each $X$ form
$$
 T_X=\widehat C_X+\max\left(0,\max_{X\le n\le hX,\ n\in\mathbb Z} W(n)\right).
$$
Choose $z_0$ to minimize $|B(n)-T_X|$ over that same integer interval. As before, using deterministic absolute errors $\le X^{-2}$ in the calculations does not affect the assertions. No primes above $4hX$ or knowledge of zero locations enter the calculation once $j,d$ are fixed.

Let $\Theta_\zeta$ be the supremum of the real parts of nontrivial zeros of $\zeta$, and $\Theta_d$ the supremum of real parts of signed sites with $U(\rho)\ne V_d(\rho)$, using $1/2$ as a baseline. Then
$$
 \boxed{\lim_{h\to\infty}
 \frac{\log\big(z_0^{b-1}+[R_d(z_0)]_+\big)}{\log z_0}
 =\max\{b,\min(\Theta_\zeta,\Theta_d)\}-1 .} \tag{12}
$$

**Proof.** The Mellin transform of $w$ is
$$
 \mathcal W(s)=\int_0^\infty w(v)v^{s-1}dv
   =\frac{(2^s-1)(2^s-2)}{s(s-1)},\qquad \mathcal W(1)=2\log2.
$$
It is nonzero in the open critical strip and decays quadratically on bounded strips. Mellin inversion of $-\zeta'/\zeta(s)\mathcal W(s)x^{s}$ from real part 2 to $-1$ gives
$$
 W(x)=\sum_{\rho:\zeta(\rho)=0,\ 0<\Re\rho<1}
 \mathrm{ord}_\rho(\zeta)\mathcal W(\rho)x^{\rho-1}+O(x^{-2}).
$$
Here the sum runs over distinct nontrivial zeros. The pole at 1 gives the stated main term. At zero $\mathcal W(0)=\log 2$ and $\zeta(0)=-1/2$, so there is no residue. For the shift, the unit-band and separated-horizontal estimates in [Continuation S12 §2](../../advances/study/continuation/S12.md) applied to the principal character give $O(T)$ on the horizontal segments in $1/16\le\Re s\le2$ at an unbounded sequence of heights. The finitely many Euler corrections are bounded there. The functional equation and Stirling's formula cover the remaining horizontal portions with the same bound and give $O(\log(2+|t|))$ for the logarithmic derivative on the new vertical line. This proves the claimed error and the unit-band count gives absolute convergence. The continuous compact ramp is Lipschitz in the logarithmic variable after normalization and summation, by Chebyshev's bound for $\sum_{n\le4x}\Lambda(n)$.

All real raw sites strictly to the right of $b$ are excluded, by the finite verification and avoidance. For $S_X=\max(0,\max_n W(n))$, (8) and the trivial absolute bound give $S_X\ll X^{\Theta_\zeta-1}$ and $S_X\gg_\sigma X^{\sigma-1}$ for every fixed $\sigma>b$ strictly below $\Theta_\zeta$. Use a fixed zero to the right of $\sigma$. The analogous lower estimate for $M_X$ holds below $\Theta_d$. If $\Theta_d>b$, the opposite sign in (8) also yields $m_X<0$ eventually. If $\Theta_d\le b$, the whole raw error is $O(X^{b-1})$ in this interval. By (11) and the projection argument for (6),
$$
 \min(M_X,S_X)-O_{d,j}(X^{c-1})\le R_d(z_0)
 \le \min\big(M_X,\ \max(m_X,S_X)+O_{d,j}(X^{c-1})\big).
$$
The estimates just proved and the additive floor in (12) give that formula. This proof allows coincidences of zeta zeros with other untwisted sites since their orders add with the same sign.

### 7.3. The exact geometric conclusion

Use §6 at $z_0$ instead of $z$. The same price formula now has the right side $\max\{b,\min(\Theta_\zeta,\Theta_d)\}-1/2$ in (10). The following criterion is equivalent to **RH for $\zeta$ alone**.

* For arbitrarily large integers $j$, take one eligible $d$ at $(a_0,j)$ and keep it fixed. For arbitrarily late searches $h$ at these fixed data, prove one actual signed price $P_{a_1}\le z_0^{1/j+o(1)}$ on the prescribed interval.

Under RH this follows from (12) and (9). Conversely, a fixed right zero of $\zeta$ eventually lies strictly right of $b$ with ordinate bounded in absolute value by $j$. Avoidance implies it is a signed site since $U(\rho)>0=V_d(\rho)$. Thus both suprema in (12) exceed $b$ at every sufficiently large $j$. Every price on the chosen interval then violates the proposed bound for all sufficiently late searches at that fixed $j,d$.

The lower price exponent is strictly positive in this last case even though the centering average (11) is already small. Dropping $S_X$ from the target would lose this detection. The selector uses a finite zeta statistic to identify which original comparisons matter. Its use of that statistic supplies no independent estimate on the comparison. The new equivalence is a reduction in the required hypotheses. A reduction in reachable Lean declarations would need separate measurement.


## 8. Finite checks and scope

Run filtered_jet_checks.py with Python 3 and mpmath 1.3. The 722 checks include both local Euler identities at the actual modulus, two gamma transforms at orders 3846 and 7688, five Mellin values of the unrestricted ramp, and the projection inequality on a list of 458,753 original uncentered ramp values. At $d=9239$ this finite list has its only contributing prime power at 258721. This is a coefficient fixture. No avoidance condition for that prime or asymptotic price estimate is inferred. The finite script checks components and performs no all-height enumeration or Lean replay.
