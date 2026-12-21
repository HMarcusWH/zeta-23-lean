# Round 8 — exact energy growth and the repaired parity upper bound

**14 December 2026. Written mathematical derivation; external zero exclusion is an explicitly named input.**

This document audits and fills in the proposed Mellin–Perron route. Sections 1–8 establish an energy-growth characterization from classical analytic facts about the Riemann zeta function, without assuming RH or the new tensor papers. Section 9 states exactly what follows after importing a zero-exclusion theorem. The Encabulator checks the separately identified algebraic interfaces and finite arithmetic instances; it does not certify the complex analysis in this document. The constants below are deliberately conservative.

## 1. The actual source family and the statement

Let $J=2^n$, $n\ge1$, and $N=2J$. For fixed real parameters $(o,e)$, start with $\mu(d)$ for $d\le J$, $o\mu(d)$ for odd $J<d\le2J$, and $e\mu(d)$ for even $J<d\le2J$. Add a constant $a$ on $J<d\le3J/2$ and a constant $b$ on $3J/2<d\le2J$. Determine $a,b$ by

$$\sum_{d\le2J}w_d/d=0,\qquad \sum_{d\le2J}w_d=-2. \tag{1.1}$$

All statements below concern this unchanged family, including the half rule $(1/2,1/2)$ and the frozen Round 7 rule $(7/16,25/32)$. Parameters are fixed independently of $J$. Constants can be made uniform on any fixed bounded parameter set.

Define the real step function and its complete energy by

$$R_J(x)=1-\sum_{d\le2J}w_d\lfloor x/d\rfloor,\qquad
E_J=\sum_{k\ge1}\frac{R_J(k)^2}{k(k+1)}.$$

Let

$$\Theta=\sup\{\Re\rho:\zeta(\rho)=0,\ 0<\Re\rho<1\}.$$

The classical functional equation and existence of nontrivial zeros give $1/2\le\Theta\le1$. The principal result of Sections 1–7 is

$$\boxed{\lim_{n\to\infty}\frac{\log(1+E_{2^n})}{\log2^n}=2\Theta-1.} \tag{1.2}$$

This is an exact characterization, not a proof that $\Theta=1/2$.

For the three basis sources with $(o,e)=(0,0),(1,0),(0,1)$, let $G_J$ be their complete energy Gram matrix and $A_J$ their periodic covariance Gram matrix. We will also prove, for every dyadic $J\ge256$,

$$\boxed{\frac{J}{98304}I_3\preceq A_J\preceq \frac{12005}{2}JI_3,} \tag{1.3}$$

and, with $L_J=J\|A_J^{-1/2}G_JA_J^{-1/2}\|_{\rm op}$,

$$\boxed{\lim_{n\to\infty}\frac{\log(1+L_{2^n})}{\log2^n}=2\Theta-1.} \tag{1.4}$$

The source restrictions are essential. These assertions are not transferred to arbitrary feasible two- or three-source families.

## 2. Repairs, boundedness, and exact-prefix cancellation

Write $M(x)=\sum_{d\le x}\mu(d)$, $m(x)=\sum_{d\le x}\mu(d)/d$, and $m_o(x)=\sum_{d\le x,\ d\ {\rm odd}}\mu(d)/d$. Empty sums are zero; in particular $S_0(s)=m(0)=M(0)=0$ when these appear in the recurrences below. Möbius inversion gives $\sum_{d\le k}\mu(d)\lfloor k/d\rfloor=1$ for every integer $k\ge1$. Consequently $R_J(x)=0$ for $1\le x<J+1$.

The identity $\mu(2d)=-\mu(d)$ for odd $d$, with $\mu(2d)=0$ for even $d$, gives the exact raw totals

$$P=(1-e)M(J)+oM(2J),$$
$$L=(1-e)m(J)+o\,m(2J)+(e-o)m_o(J)/2. \tag{2.1}$$

Set

$$H_A=\sum_{J<d\le3J/2}1/d,\quad H_B=\sum_{3J/2<d\le2J}1/d,\quad D=H_A-H_B.$$

Then

$$S=a+b=-2(P+2)/J,\quad r_0=-L,\quad
a=(r_0-H_BS)/D,\quad b=(H_AS-r_0)/D. \tag{2.2}$$

There are $J/2$ terms in each half. Pairing denominators $J+k$ and $3J/2+k$ gives $D\ge1/12$, $H_B/D\le3$, and $H_A/D\le4$. For example, each difference is at least $1/(6J)$, while

$$\frac3{J+k}-\frac4{3J/2+k}=\frac{J/2-k}{(J+k)(3J/2+k)}\ge0.$$

Here is an elementary uniform coefficient bound, included so the endpoint $\Theta=1$ does not need an unproved cancellation estimate. At integer $n$,

$$n\,m(n)=1+\sum_{d\le n}\mu(d)\{n/d\},$$

so $|m(n)|\le1$ (the $d=1$ fractional part is zero and there are at most $n-1$ remaining terms). Also

$$m_o(x)=\sum_{j\ge0}2^{-j}m(x/2^j),\qquad |m_o(x)|\le2.$$

The sum is finite. Since $|M(J)+2|\le J$ for $J\ge2$, and each parity in the free tail contains $J/2$ terms, put

$$R_*=|1-e|+|o|+|o-e|,\qquad S_*=2+|o|+|e|.$$

Equations (2.1)–(2.2) give $|r_0|\le R_*$, $|S|\le S_*$ and

$$|w_d|\le W(o,e):=\max\{1,\max(|o|,|e|)+12R_*+4S_*\}. \tag{2.3}$$

In particular all three basis sources have coefficient cap 49. Balance gives

$$R_J(x)=1+\sum_dw_d\{x/d\},$$

which is bounded for each $J$. The second condition in (1.1) makes its periodic mean zero. The first condition is the one needed for the Mellin identity below.

## 3. Complete Mellin identity, including its endpoint at the pole

Because $R_J$ is constant on $[k,k+1)$,

$$E_J=\int_1^\infty |R_J(x)|^2\frac{dx}{x^2}. \tag{3.1}$$

Write $W_J(s)=\sum_{d\le2J}w_dd^{-s}$. For $\Re s>1$, absolute convergence permits termwise integration and

$$\int_1^\infty \lfloor x/d\rfloor x^{-s-1}dx
=\frac{d^{-s}\zeta(s)}s.$$

Thus

$$H_J(s):=\int_1^\infty R_J(x)x^{-s-1}dx
=\frac{1-\zeta(s)W_J(s)}s. \tag{3.2}$$

The left side is holomorphic on $\Re s>0$ because $R_J$ is bounded. On the right, $W_J(1)=0$ by balance, so the simple pole of $\zeta$ at 1 is removable in the product. Analytic continuation therefore proves (3.2) throughout $\Re s>0$, with the removable value at 1. In fact $\zeta(s)W_J(s)\to W'_J(1)$ there. No contour is shifted across an uncancelled zeta pole.

Let $f_J(u)=e^{-u/2}R_J(e^u)$ for $u\ge0$ and zero otherwise. This lies in both $L^1(\mathbb R)$ and $L^2(\mathbb R)$. Its Fourier transform is $H_J(1/2+it)$. Plancherel, with Fourier transform $\int f(u)e^{-itu}du$, yields the exact identity

$$\boxed{E_J=\frac1{2\pi}\int_{\mathbb R}
\frac{|1-\zeta(1/2+it)W_J(1/2+it)|^2}{1/4+t^2}dt.} \tag{3.3}$$

This is the complete energy. No time tail, frequency tail, or signed cross term has been omitted.

## 4. A height-uniform reciprocal bound right of the zero supremum

Assume for this section that $\Theta<1$. For every fixed $\sigma_0>\Theta$ and every $\eta>0$,

$$\frac1{|\zeta(\sigma+it)|}\ll_{\sigma_0,\eta}(2+|t|)^\eta
\quad(\sigma\ge\sigma_0). \tag{4.1}$$

At the pole of $\zeta$, the reciprocal is assigned its removable value zero. It suffices to prove (4.1) for $\Theta<\sigma_0<1$, since increasing $\sigma_0$ only restricts the region.

Here are the analytic details sometimes hidden in an invocation of a zero-free-half-plane estimate. Set $h=(\sigma_0-\Theta)/4$, and consider disks centred at $3+it$, for $|t|$ sufficiently large. The disk of radius $R=3-\Theta-h$ contains no zero or pole of $\zeta$, so it admits a holomorphic logarithm. Choose its value at the centre to agree with the absolutely convergent Euler-product logarithm. Polynomial growth of $\zeta$ in fixed vertical strips, obtained for example by Euler–Maclaurin continuation, gives $\Re\log\zeta\ll_h\log(2+|t|)$ on this disk. Borel–Carathéodory gives

$$|\log\zeta|\ll_h\log(2+|t|)$$

on the concentric disk of radius $R_o=3-\Theta-2h$. On the smaller disk of radius $R_i=3-(1+h)$, the Euler-product logarithm is bounded by a constant depending on $h$, because its real part lies at least $1+h$.

The target radius $r=3-\sigma_0$ satisfies $R_i<r<R_o$. Hadamard's three-circles theorem, applied to this holomorphic logarithm, gives

$$|\log\zeta(\sigma+it)|\ll_h(\log(2+|t|))^\alpha,
\qquad \alpha=\frac{\log(r/R_i)}{\log(R_o/R_i)}<1,$$

for $\sigma_0\le\sigma\le1+h$. Exponentiation bounds both $\zeta$ and its reciprocal by $\exp(C_h(\log(2+|t|))^\alpha)$, which is at most $C_{h,\eta}(2+|t|)^\eta$ for every $\eta>0$. For $\sigma\ge1+h$, absolute convergence supplies a fixed bound. On bounded heights, continuity of $1/\zeta$ on the zero-free region supplies the remaining constant. This proves (4.1). Borel–Carathéodory alone would only have given a fixed polynomial loss; the three-circles step is necessary here.

## 5. Perron with both parameters controlled

For $s=1/2+it$ put $S_N(s)=\sum_{d\le N}\mu(d)d^{-s}$. Fix a requested final loss $\varepsilon>0$ and set

$$r=\min\{\varepsilon/4,(1-\Theta)/4,1/8\},\quad
\delta=r/4,\quad \kappa=r/8,\quad a=\Theta-1/2+\delta>0. \tag{5.1}$$

We claim

$$\boxed{|S_N(1/2+it)|\ll_{\varepsilon,\Theta}
N^{\Theta-1/2+r}(2+|t|)^{r/8}.} \tag{5.2}$$

Take $X=N+1/2$ and $U=X^2$. Truncated Perron on the line $\Re z=1$ gives

$$S_N(s)=\frac1{2\pi i}\int_{1-iU}^{1+iU}
\frac{X^z}{z\zeta(s+z)}dz+O(X\log X/U). \tag{5.3}$$

The error is uniform in $t$. To see this directly, the usual Perron kernel error is bounded by

$$\sum_{n\ge1}n^{-1/2}(X/n)
\min\{1,[U|\log(X/n)|]^{-1}\}.$$

For $n\notin[X/2,2X]$ this is $O(X/U)$; for the remaining $n$, the half-integer $X$ makes $|n-X|\ge1/2$, and summing the reciprocal distances gives $O(\sqrt X\log X/U)$. This proves the deliberately weaker error in (5.3), without a height-dependent divisor sum.

Shift the rectangle to $\Re z=a$. Its real parts satisfy $\Re(s+z)\ge\Theta+\delta$. The integrand has no poles inside: $1/\zeta$ is holomorphic there, including its zero at 1, and $a>0$ leaves the Perron pole $z=0$ outside the rectangle. Apply (4.1) with exponent $\kappa$.

The new vertical integral is at most

$$C X^a(2+|t|)^\kappa U^\kappa\log X,$$

where $C$ may depend on $a$. The two horizontal integrals together are at most

$$C XU^{\kappa-1}(2+|t|)^\kappa.$$

Here $2+|t+v|\le(2+|t|)(1+|v|)$ makes the dependence on arbitrary $t$ explicit. Absorb $\log X$ by $C_rX^{r/4}$. The vertical exponent is

$$a+2\kappa+r/4=\Theta-1/2+3r/4\le\Theta-1/2+r.$$

The horizontal exponent is $-1+2\kappa<0$, and the Perron error is $O(\log X/X)$. Since $\Theta-1/2+r>0$, both are smaller than the right side of (5.2). This proves the claimed bound for every $N\ge1$ and every real $t$ after adjusting a fixed constant for small $N$.

### Odd and even restrictions

Let $O_N(s)=\sum_{d\le N,\ d\ {\rm odd}}\mu(d)d^{-s}$. Then exactly

$$S_N(s)=O_N(s)-2^{-s}O_{\lfloor N/2\rfloor}(s),$$
$$O_N(s)=\sum_{j\ge0}2^{-js}S_{\lfloor N/2^j\rfloor}(s). \tag{5.4}$$

At real part $1/2$, insert (5.2). The absolute sum is bounded by the geometric series $\sum_j2^{-j(\Theta+r)}$. Therefore the same $N$ and $t$ exponents hold for $O_N$, the even part, and any fixed linear combination of their dyadic tails. Restricting to odd indices does not introduce an uncontrolled factor at powers of two.

### The two repairs

Partial summation of (5.2) at $t=0$ gives

$$M(N)=\sqrt N S_N(1/2)-\frac12\int_1^NS_x(1/2)x^{-1/2}dx
\ll N^{\Theta+r}. \tag{5.5}$$

Since $\Theta+r<1$, partial summation makes the Möbius Dirichlet series locally uniformly convergent on $\Re s>\Theta+r$. It agrees with $1/\zeta(s)$ on $\Re s>1$, hence throughout their common holomorphic region. At $s=1$ its value is zero. Its tail estimate gives

$$m(N)=-\sum_{d>N}\mu(d)/d\ll N^{\Theta-1+r}. \tag{5.6}$$

The dyadic identity for $m_o$ in Section 2 gives the same estimate, because $\sum_j2^{-j(\Theta+r)}$ converges. Substituting these estimates and (5.5) into (2.1)–(2.2), with $D\ge1/12$, gives

$$|a|+|b|\ll_{o,e,\varepsilon,\Theta}J^{\Theta-1+r}. \tag{5.7}$$

The constant term $4/J$ in $S$ is smaller than this bound. Each repair Dirichlet polynomial is at most its coefficient magnitude times $\sum_{J<d\le2J}d^{-1/2}\ll\sqrt J$. Thus it is $O(J^{\Theta-1/2+r})$ uniformly in height. Together with (5.2) and (5.4), this proves

$$\boxed{|W_J(1/2+it)|\ll J^{\Theta-1/2+r}(2+|t|)^{r/8}.} \tag{5.8}$$

This establishes the uniform estimate for the actual repaired source, not just for its Möbius prefix.

## 6. The complete upper estimate and the endpoint case

Classical convexity on the critical line gives, for any fixed $\nu>0$,

$$|\zeta(1/2+it)|\ll_\nu(2+|t|)^{1/4+\nu}.$$

Only the elementary convexity exponent is used; no Lindelöf hypothesis is needed. It follows by Phragmén–Lindelöf between $1+\eta$ and $-\eta$, using the functional equation and Stirling on the left boundary. Choose $\nu=1/16$. In (3.3), use $|1-z|^2\le2+2|z|^2$ and (5.8). The height tail is bounded by a constant times

$$|t|^{-3/2+1/8+r/4}\le |t|^{-43/32}\quad(|t|\ge1),$$

which is integrable. Hence, if $\Theta<1$,

$$E_J\ll_{o,e,\varepsilon,\Theta}1+J^{2\Theta-1+2r}
\ll_{o,e,\varepsilon,\Theta}J^{2\Theta-1+\varepsilon}. \tag{6.1}$$

The case $\Theta=1$ is handled independently. The coefficient cap (2.3) and balance imply $|R_J(x)|\le1+2JW$, while exact-prefix cancellation gives $R_J(x)=0$ before $J+1$. Therefore

$$E_J\le(1+2JW)^2\int_{J+1}^\infty x^{-2}dx
=\frac{(1+2JW)^2}{J+1}=O_{o,e}(J). \tag{6.2}$$

This gives the required upper exponent 1 without assuming any zero-free strip of fixed positive width.

## 7. Matching lower bound and exact exponent

Fix one nontrivial zero $\rho=\sigma+i\gamma$ with $\sigma>1/2$. Evaluating (3.2) there gives $H_J(\rho)=1/\rho$. The exact prefix and Cauchy–Schwarz yield

$$\frac1{|\rho|^2}
=\left|\int_{J+1}^\infty R_J(x)x^{-\rho-1}dx\right|^2
\le E_J\int_{J+1}^\infty x^{-2\sigma}dx,$$

so

$$\boxed{E_J\ge\frac{2\sigma-1}{|\rho|^2}(J+1)^{2\sigma-1}.} \tag{7.1}$$

The zero is fixed before $J\to\infty$; there is no need to identify a rightmost zero or bound its height uniformly. Taking a lower limit and then the supremum over fixed zeros gives $\liminf\log(1+E_J)/\log J\ge2\Theta-1$ when $\Theta>1/2$. When $\Theta=1/2$, the nonnegativity of $\log(1+E_J)$ supplies the lower bound zero. Equation (6.1), with arbitrarily small $\varepsilon$, or (6.2) at the endpoint, supplies the matching upper limit. This proves (1.2), including along all dyadic scales.

## 8. Uniform conditioning of the whole three-source span

For a real linear combination of the basis sources write $\alpha=(\alpha_0,\alpha_o,\alpha_e)$ and

$$\beta=\alpha_0+\alpha_o+\alpha_e,\quad u=\alpha_o,\quad v=\alpha_e.$$

Its prefix coefficients are $\beta\mu(d)$. On the free tail they are $u\mu(d)$ for odd $d$ and $v\mu(d)$ for even $d$, plus one common repair constant on each of the two halves. Both repair constants depend linearly on $\alpha$. The corresponding residual is $\sum_i\alpha_iR^{(i)}$, with constant term $\beta$, not necessarily 1. Its periodic mean is zero.

For any weights, define

$$B_q=\sum_{m\le2J/q}w_{mq}/m,\qquad
\kappa_q=\frac{J_2(q)}{12q^2},$$

where $J_2$ is the second Jordan totient. The exact centered covariance decomposition is

$$\alpha^TA_J\alpha=\sum_{q=2}^{2J}\kappa_qB_q^2. \tag{8.1}$$

It also equals $\sum_{a,b}w_aw_b(\gcd(a,b)^2-1)/(12ab)$. This covariance is the average over the integer points in a common integer period. It follows by covariance of the centered discrete fractional parts, or by expanding (8.1) and using $\sum_{q\mid g}J_2(q)=g^2$. For the balanced sources used here, the real residual is constant between consecutive integers, so the complete-period continuous mean square agrees as well. Thus (8.1) applies to every real source coordinate, including negative coordinates.

### 8.1 Tail parity directions cannot disappear into the repair constants

For $q>J$, $B_q=w_q$. The elementary telescoping estimate

$$\sum_{m\ge1}(2m+1)^{-2}<\sum_{m\ge1}[4m(m+1)]^{-1}=1/4$$

implies $\sum_p p^{-2}<1/2$. The finite-product inequality $\prod(1-x_i)\ge1-\sum x_i$ gives $\kappa_q>1/24$ for all $q\ge2$.

Each of the intervals $(J,3J/2]$ and $(3J/2,2J]$ contains exactly $J/4$ indices of each parity for dyadic $J\ge8$. For $J\ge256$, in each parity class in each interval there are at least $J/64$ squarefree indices and at least $J/64$ nonsquarefree indices. Here are all four elementary bounds:

| Class in one tail half | Lower count | Why it applies |
|---|---:|---|
| Odd squarefree | $3J/16-\sqrt{2J}\ge J/16$ | Remove odd prime-square multiples; each costs at most $J/(4p^2)+1$. |
| Even squarefree | $3J/32-\sqrt J\ge J/32$ | Start with $d\equiv2\pmod4$; remove odd prime squares dividing $d/2$. |
| Odd nonsquarefree | $J/36-1\ge J/64$ | Count the odd multiples of 9, spaced by 18. |
| Even nonsquarefree | $J/8$ | Count the multiples of 4. |

For the even squarefree row the candidates number $J/8$ and each odd prime square removes at most $J/(8p^2)+1$. These bounds use only the displayed reciprocal-square estimate and the trivial bound for the number of possible primes. They hold for every scale beyond the threshold, not by extrapolating finite counts.

Let a parity class have $n_0$ zero Möbius values and $n_1$ values in $\{-1,1\}$. For any real $c,t$,

$$\sum_{d\ {\rm in\ class}}(t\mu(d)+c)^2
\ge t^2\frac{n_0n_1}{n_0+n_1}
\ge\frac{J}{1024}t^2. \tag{8.2}$$

The first inequality follows by minimizing over $c$ and using $|\sum\mu|\le n_1$. An exact polynomial identity supporting it is, for $p,m,z\ge0$, $N=p+m+z$,

$$N[p(c+t)^2+m(c-t)^2+zc^2]-z(p+m)t^2
=[Nc+(p-m)t]^2+4pmt^2.\tag{8.3}$$

Apply (8.2) to both halves and both parities, and multiply by $1/24$. Even if the four constants had been allowed to differ independently, the result would remain

$$\alpha^TA_J\alpha\ge\frac{J}{12288}(u^2+v^2). \tag{8.4}$$

### 8.2 The prefix direction also costs a fixed multiple of J

For odd squarefree $q\in(2J/3,J]$, put $z=w_{2q}$. Then

$$B_q=\beta\mu(q)+z/2,\quad B_{2q}=z,\quad
\kappa_{2q}=3\kappa_q/4.$$

The pair contributes

$$\kappa_q[(\beta\mu(q)+z/2)^2+3z^2/4]
=\kappa_q[(z+\beta\mu(q)/2)^2+3\beta^2/4]
\ge3\beta^2/64. \tag{8.5}$$

Here $\kappa_q>1/16$ because $q$ is odd. There are at least $J/6-1$ odd integers in the interval. Removing odd prime-square multiples leaves at least

$$J/8-\sqrt J/2-1\ge J/16$$

for every dyadic $J\ge128$. The pairs $(q,2q)$ are disjoint. Thus

$$\alpha^TA_J\alpha\ge3J\beta^2/1024. \tag{8.6}$$

Some terms in (8.4) and (8.6) overlap, so adding them directly would double-count. Use half their sum instead. Since the smaller coefficient is $1/12288$,

$$\alpha^TA_J\alpha\ge\frac{J}{24576}(\beta^2+u^2+v^2).$$

Finally,

$$4(\beta^2+u^2+v^2)-[(\beta-u-v)^2+u^2+v^2]
=\beta^2+(\beta+u)^2+(\beta+v)^2+(u-v)^2\ge0,$$

so $\|\alpha\|_2^2\le4(\beta^2+u^2+v^2)$. This proves the lower half of (1.3).

### 8.3 Upper conditioning bound

If $|w_d|\le W$, then $|B_q|\le W H_{\lfloor N/q\rfloor}$. Since $\kappa_q\le1/12$ and $H_m\le1+\log m$,

$$\sum_{q=2}^N\kappa_qB_q^2
\le\frac{W^2}{12}\sum_{q=1}^N(1+\log(N/q))^2
\le\frac{5W^2N}{12}. \tag{8.7}$$

The last step is the right Riemann-sum bound for the decreasing integrable function $(1-\log x)^2$ on $(0,1]$, whose integral is 5. The three basis coefficient caps 49 give $W\le49\|\alpha\|_1\le49\sqrt3\|\alpha\|_2$. With $N=2J$, (8.7) gives the upper half of (1.3).

### 8.4 Compression has the same exact exponent

Positivity of $G_J$ and (1.3) imply

$$L_J\le98304\|G_J\|_{\rm op}\le98304\,\operatorname{tr}G_J.$$

The trace is the sum of the three basis energies, so (6.1) or (6.2) supplies its upper exponent. Conversely take the repaired zero-tail basis vector $e_0$. The Rayleigh quotient and (1.3) give

$$L_J\ge\frac{J\,e_0^TG_Je_0}{e_0^TA_Je_0}
\ge\frac2{12005}E_J^{(0)}.$$

Its scalar exact exponent is (1.2). This proves (1.4), without optimizing a source or assuming an affine-simplex restriction.

## 9. Exact external closure and its boundary

The previous sections establish, with no imported tensor theorem,

$$\Theta=1/2
\iff E_J=J^{o(1)}\text{ for any fixed repaired parity source}
\iff L_J=J^{o(1)}. \tag{9.1}$$

Here $E_J=J^{o(1)}$ means $E_J\ll_\varepsilon J^\varepsilon$ for every $\varepsilon>0$, equivalently the logarithmic expression with $1+E_J$ tends to zero. This notation does not assert that the energy itself tends to 1. The same convention applies to $L_J$.

Consequently, **if the imported zero-exclusion statement $\Theta=1/2$ is accepted**, then for every $\varepsilon>0$ there is $C_\varepsilon<\infty$ such that, for every sufficiently large dyadic $J$,

$$\boxed{G_J\preceq C_\varepsilon J^{-1+\varepsilon}A_J.} \tag{9.2}$$

Also every fixed feasible affine combination, including the frozen parity rule, satisfies $E_J\ll_\varepsilon J^\varepsilon$. Thus the originally requested cofinal subpower upper is obtained on the entire sufficiently large dyadic sequence. The finitely many earlier levels may be absorbed into the constant wherever the matrix is invertible, but that is not needed for the asymptotic obligation.

There are two legitimate external interfaces:

1. Import the classical zero-exclusion theorem stated by the attached Dedekind paper, specialized to $\mathbb Q$.
2. Use the already pinned `Bridge.md` with the exact common-functional statements ERH 4.2, 4.3, 5.5 and 5.6. The bridge supplies the uniform regular prime-excess data; the two tensor estimates then contradict one another for the same family. This bypasses the paper's prime-excess lemma and final theorem, but retains the four tensor inputs and their dependencies.

The detailed paper audit records a further live dependency on *Euclidean geometry in the asymptotic spectrum of tensors*, besides the three attachments. It is not erased by selecting the second interface. Neither interface is an independent Encabulator-native proof of zero exclusion. This session does not claim a new Lean build of (3.3), (5.2), (1.2), (1.3), (1.4), or (9.2).

The important noncircular order is: establish (1.2) and (1.4) from analytic facts; import zero exclusion from a separately identified theorem; specialize the exponent and obtain (9.2). Assuming (9.2) to justify (5.2), or quoting RH to claim a native independent proof of RH, would be circular and is not done here.

## 10. Changes made to the proposal

The Mellin idea survives, but its proof needed four substantial additions: a three-circles argument for arbitrarily small reciprocal-zeta height loss; a Perron truncation with the height variable uniform; propagation through odd/even restrictions and both actual repairs; and an explicit all-scale Gram coercivity proof. The overlap between the prefix and tail variance bounds also requires a factor of one half when they are combined. The upper bound is not the fixed constant-three inequality tested in Round 7: it is the requested $C_\varepsilon J^{-1+\varepsilon}$ inequality, with constants depending on $\varepsilon$.

## Sources and proof dependencies

- Proposed path: the attached `Pasted text(20261214-185634).txt`, SHA-256 `a2c938666d15523072e385b2138c66bb46f948838d79f67d22ca929005198418`.
- Original family and covariance: Round 6 `THEORETICAL_AUDIT.md` Sections 5 and 12; Round 7 `THEORY_REPORT.md` Sections 2–4. Their relevant elementary proofs have been restated here.
- Pinned bridge: HMarcusWH/zeta-23-lean, commit `22f55b2e145b5b2c665d023a842163ef700ed67e`, `research/step4-local-20261212/transfer/Bridge.md`; original-byte SHA-256 `43aa86038a37dfbbedca4dd300e9a365454585a55e4c84ec1d6409b10e600eff`.
- Attached Dedekind paper, PDF pp29–37, for the four external theorem statements. The source manifest identifies all three exact PDF hashes.
- Classical analytic inputs: Möbius inversion; zeta continuation, functional equation and polynomial growth in fixed strips; the simple pole at 1; Perron's formula with its elementary truncated-kernel estimate; Borel–Carathéodory; Hadamard three-circles; Phragmén–Lindelöf and Stirling; Fourier Plancherel. The particular uniform estimates needed from these tools are derived in Sections 3–6.

**Proof status:** passed independent written mathematical review, with no required mathematical correction identified. Two explanatory conventions were then added: empty sums and the integer-period meaning of covariance. `INDEPENDENT_REVIEW.md` preserves the reviewed draft hash and detailed checks; the final manifest records the final document hash. The separate engine receipts identify exactly which finite and algebraic interfaces were checked by software. Imported tensor statements and independent zero exclusion remain visibly external dependencies.
