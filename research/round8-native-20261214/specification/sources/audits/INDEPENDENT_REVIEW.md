# Independent review of the Round 8 analytic closure

**Reviewer:** the ATG audit agent, independently of the author of the analytic draft.

**Reviewed analytic draft SHA-256:** `cc76f932497fa306ddd056c7787aa87dd13e61c1d50eb20d3cd0646a459260b7`.

**Scope:** the complete document ANALYTIC_CLOSURE.md, Sections 1–10 and source/dependency notes, as first supplied for review on 14 December 2026.

## Disposition

**Passed this written mathematical review. No fatal error or required mathematical correction was found.** The proof establishes the stated energy and compression exponent laws from the listed classical analytic facts, without using the tensor papers or assuming RH. The specialization to a subpower bound remains conditional on the explicitly named external zero-exclusion input.

This is an independent prose/math review, not a proof-kernel verification. In particular it does not certify the external tensor statements, the pinned Bridge, or an implementation of the complex analysis. Those are separately identified dependencies.

The principal checked conclusions are:

$$
\lim_{n\to\infty}\frac{\log(1+E_{2^n})}{\log 2^n}=2\Theta-1,
$$

for every fixed repaired parity source in the stated family,

$$
\frac{J}{98304}I_3\preceq A_J\preceq\frac{12005}{2}JI_3
\quad\text{for dyadic }J\ge256,
$$

and the corresponding exponent law for

$$
L_J=J\|A_J^{-1/2}G_JA_J^{-1/2}\|_{\mathrm{op}}.
$$

No amendment to the constants was needed. Their conservatism is useful because the proof of the all-scale threshold is elementary.

## 1. Source identities and repairs

I checked the raw weighted and unweighted totals rather than treating the proposal's source description as an assumption.

Let $O(x)$ be the sum of $\mu(d)$ over odd $d\le x$. The exact identity

$$
M(x)=O(x)-O(x/2)
$$

implies that the even Möbius sum in $(J,2J]$ is $-M(J)$ and the odd sum in that interval is $M(2J)$. This verifies

$$
P=(1-e)M(J)+oM(2J).
$$

For reciprocal weights,

$$
m(x)=m_o(x)-\tfrac12m_o(x/2).
$$

Consequently the weighted even tail is $-m(J)+m_o(J)/2$ and the odd tail is $m(2J)-m_o(J)/2$. This gives the printed expression for $L$.

The repair system has exactly $J/2$ coordinates in each half. Its solution in (2.2) is correct. Pairing $J+k$ with $3J/2+k$ gives a difference at least $1/(6J)$, hence $D\ge1/12$. The additional paired inequality gives $3H_A\ge4H_B$, equivalently $H_B/D\le3$ and $H_A/D\le4$.

The coefficient cap does not conceal a cancellation conjecture. The identity

$$
n\,m(n)=1+\sum_{d\le n}\mu(d)\{n/d\}
$$

gives $|m(n)|\le1$, and the dyadic recurrence gives $|m_o(x)|\le2$. Also $|M(J)+2|\le J$ for $J\ge2$: the first two Möbius values cancel, and all later terms have absolute value at most one. These yield the stated $R_*$, $S_*$ and cap. The three basis rules have caps no larger than 49.

Exact-prefix cancellation holds on the whole real interval $[1,J+1)$, not merely at integer sample points, because every floor in the residual is constant on each $[k,k+1)$.

## 2. Mellin identity and complete energy

The identity

$$
\int_1^\infty \lfloor x/d\rfloor x^{-s-1}\,dx
=d^{-s}\zeta(s)/s
$$

is valid first for $\Re s>1$. Balance gives boundedness of the residual and $W_J(1)=0$, so both sides of the claimed Mellin identity continue holomorphically to $\Re s>0$. At $s=1$, the product $\zeta(s)W_J(s)$ has removable value $W'_J(1)$; this is the correct value and sign.

The substitution $x=e^u$ gives

$$
\int_{\mathbb R}|e^{-u/2}R_J(e^u)\mathbf 1_{u\ge0}|^2du
=\int_1^\infty |R_J(x)|^2x^{-2}dx.
$$

The transformed function is in both $L^1$ and $L^2$ for every fixed $J$. Its Fourier transform is $H_J(1/2+it)$ under the stated convention. Thus the factor $1/(2\pi)$ and denominator $1/4+t^2$ in (3.3) are correct. This indeed represents the full infinite energy.

## 3. Reciprocal zeta estimate: the potentially delicate uniformity

I checked the disk geometry, branch choice and exponent reduction in Section 4.

For $\Theta<\sigma_0<1$, put $h=(\sigma_0-\Theta)/4$. The largest disk centered at $3+it$ has left edge $\Theta+h>0$. At sufficiently large $|t|$, it contains neither the pole at one nor a trivial zero, and it lies strictly to the right of every nontrivial zero. It therefore admits a holomorphic logarithm. Its value at the center fixes the branch to agree with the Euler-product logarithm on the smaller disk.

The three relevant radii satisfy

$$
0<R_i=2-h<r=3-\sigma_0<R_o=3-\Theta-2h<R=3-\Theta-h.
$$

Polynomial growth of zeta on a fixed strip bounds the real part of this logarithm by $O_h(\log(2+|t|))$. Borel–Carathéodory controls the modulus on $R_o$ because the center value is bounded. On $R_i$, absolute convergence bounds the logarithm by a constant depending only on $h$.

Hadamard three-circles therefore gives a power $\alpha<1$ of $\log(2+|t|)$ at the target radius. Its exponent is the printed

$$
\alpha=\frac{\log(r/R_i)}{\log(R_o/R_i)}.
$$

Exponentiating yields $|\zeta|^{\pm1}\le\exp(O_h((\log(2+|t|))^\alpha))$, hence any fixed positive power $(2+|t|)^\eta$ after adjusting a constant. This is the needed subpower height loss. Borel–Carathéodory alone would not have sufficed.

The construction is uniform for all $\sigma\in[\sigma_0,1+h]$. Absolute convergence handles $\sigma\ge1+h$. For bounded heights, continuity of the reciprocal, with its removable zero at one, handles the compact strip; absolute convergence again controls its unbounded right end. Thus (4.1) has the claimed range.

This argument uses the zero-free half-plane supplied by the *definition* of $\Theta$ when $\Theta<1$. It does not assume that $\Theta=1/2$.

## 4. Perron truncation and contour shift

The Perron kernel error is uniform in $t$ because the coefficient magnitude is $|\mu(n)n^{-it}|n^{-1/2}\le n^{-1/2}$. Off $[X/2,2X]$, the displayed error sum is $O(X/U)$. Within that interval, the half-integer cutoff gives $|n-X|\ge1/2$, and the error is bounded by $O(\sqrt X\log X/U)$. Thus the weaker $O(X\log X/U)$ statement is valid.

The shifted line has

$$
a=\Theta-\tfrac12+\delta>0,\qquad
\Re(s+z)\ge\Theta+\delta.
$$

The reciprocal zeta function is holomorphic throughout the rectangle, including its zero at one. The Perron pole $z=0$ lies to the left of the rectangle. No residue is omitted.

The estimate

$$
2+|t+v|\le(2+|t|)(1+|v|)
$$

correctly separates the unrestricted external height from the integration height. With $U=X^2$, the vertical integral is

$$
O(X^{a+2\kappa}(2+|t|)^\kappa\log X),
$$

and the combined horizontal contribution is

$$
O(X^{-1+2\kappa}(2+|t|)^\kappa).
$$

The chosen $r,\delta,\kappa$ imply $a<1$, $\Theta+r<1$, $\kappa=r/8$, and

$$
a+2\kappa+r/4=\Theta-\tfrac12+3r/4.
$$

All losses fit within (5.2). Constants may depend on the fixed positive distance from the zero supremum; the statement allows this.

## 5. Odd/even restrictions, harmonic tails and repairs

The odd recurrence (5.4) is exact, with the convention that a sum below one is zero. Its absolute terms are bounded by a geometric factor

$$
2^{-j/2}2^{-j(\Theta-1/2+r)}
=2^{-j(\Theta+r)}.
$$

This is summable. There is no missing factor growing with the number of powers of two.

Partial summation of the $t=0$ estimate gives $M(N)=O(N^{\Theta+r})$. Since $\Theta+r<1$, the Möbius Dirichlet series converges locally uniformly in $\Re s>\Theta+r$. Analytic continuation from $\Re s>1$ identifies it with $1/\zeta(s)$, whose value at one is zero. Therefore

$$
m(N)=-\sum_{d>N}\mu(d)/d
$$

is justified; it is not an unproved assertion about the sum at one. Partial summation of the tail gives $O(N^{\Theta-1+r})$.

The same dyadic recurrence transfers this bound to $m_o$. In the dyadic family its arguments are integer powers-of-two quotients until the sum ends; no floor difficulty affects the claimed estimate. The repair equations then give (5.7), including the smaller $4/J$ term. The ordinary absolute bound for each repair polynomial is $O(\sqrt J)$ times its coefficient, uniformly in height. This verifies (5.8) for the actual source.

## 6. Energy upper, endpoint and lower detector

With the convexity estimate using $\nu=1/16$, the squared integrand tail is bounded by

$$
|t|^{-3/2+1/8+r/4}.
$$

Since $r\le1/8$, this exponent is at most $-43/32<-1$. The integral converges with a constant independent of $J$. Also $2r\le\varepsilon$ by construction, so (6.1) has the required exponent.

When $\Theta=1$, the separate coefficient-bound argument gives $E_J=O(J)$ and does not invoke a nonexistent fixed zero-free strip. This endpoint treatment is necessary and correct.

For a fixed zero $\rho$ to the right of the critical line, evaluating the Mellin identity gives $H_J(\rho)=1/\rho$. Cauchy–Schwarz with the complete energy and the prefix interval yields exactly

$$
E_J\ge\frac{2\Re\rho-1}{|\rho|^2}(J+1)^{2\Re\rho-1}.
$$

Taking $J\to\infty$ for each fixed zero before taking the supremum of its real part avoids any unjustified height-uniform lower-bound constant. No rightmost zero needs to exist. This proves the matching exponent, including $\Theta=1$ by a supremum argument and $\Theta=1/2$ by nonnegativity.

## 7. Explicit Gram coercivity: constants and overlap

I checked the Jordan-totient covariance decomposition, the counting bounds, the completed squares and the coordinate conversion.

The covariance formula is the centered fractional-part covariance over integer periods. Expanding

$$
\sum_{q\ge2}\frac{J_2(q)}{12q^2}
\left(\sum_m\frac{w_{mq}}m\right)^2
$$

gives the claimed $(\gcd(a,b)^2-1)/(12ab)$ kernel. The source combination has constant term $\beta$ and total weight $-2\beta$, so its mean is zero; it is not being incorrectly treated as a residual with constant term one.

The reciprocal-square bound gives $\kappa_q>1/24$ for all $q$, and $\kappa_q>1/16$ for odd $q$. The odd tail squarefree count uses at most $J/(4p^2)+1$ removals per odd prime. The even count starts with $d\equiv2\pmod4$ and uses at most $J/(8p^2)+1$ removals per odd prime. At $J=256$,

$$
3J/32-\sqrt J=J/32,
$$

and this is the tightest of the stated threshold comparisons. All four lower counts are therefore valid for every dyadic $J\ge256$.

Each parity class in a tail half has exactly $J/4$ entries. From $n_0,n_1\ge J/64$,

$$
\frac{n_0n_1}{n_0+n_1}\ge\frac{J}{1024}.
$$

The polynomial identity (8.3) is correct and proves the minimization bound for all real source coefficients, including negative values. Two halves then give the tail constant $J/12288$.

For the prefix interval, the number of possible odd prime divisors in the squarefree removal is at most $\sqrt J/2$. This justifies

$$
\#\{q\in(2J/3,J]:q\text{ odd squarefree}\}
\ge J/8-\sqrt J/2-1\ge J/16
$$

at dyadic $J\ge128$. Each pair $(q,2q)$ is disjoint from the other pairs. The cofactor formula and ratio $\kappa_{2q}=3\kappa_q/4$ hold because $q$ is odd and $q>2J/3$. Completing the square gives (8.5) and then (8.6).

The tail and prefix estimates may share terms. The draft correctly takes half their sum. Its coordinate identity implies

$$
\|\alpha\|_2^2\le4(\beta^2+u^2+v^2),
$$

yielding exactly $J/98304$.

For the upper bound, the right Riemann-sum inequality is in the correct direction because $(1-\log x)^2$ is decreasing on $(0,1]$ and has integral five. With $W\le49\sqrt3\|\alpha\|_2$ and $N=2J$, its constant is

$$
\frac{5}{12}\,(49^2\cdot3)\,(2J)
=\frac{12005}{2}J.
$$

No numerical extrapolation is needed for either constant.

## 8. Compression exponent and conditional closure

For positive definite $A_J$,

$$
L_J=J\sup_{\alpha\ne0}
\frac{\alpha^TG_J\alpha}{\alpha^TA_J\alpha}.
$$

The lower Gram bound gives $L_J\le98304\,\mathrm{tr}G_J$. Its trace is the sum of the three basis energies. The upper Gram bound and the zero-tail basis vector give $L_J\ge(2/12005)E_J^{(0)}$. The scalar exponent law on those energies therefore proves the matrix exponent law.

A fixed source $(o,e)$ is the affine combination with coordinates $(1-o-e,o,e)$, including its uniquely determined repairs. The conditional statement about the frozen rule and other fixed feasible affine combinations is therefore valid.

Finally, an externally supplied $\Theta=1/2$ specializes the exponent law to the required all-large-dyadic subpower bound and hence to

$$
G_J\preceq C_\varepsilon J^{-1+\varepsilon}A_J.
$$

The dependence on the external zero-exclusion theorem remains substantive. The analytic proof establishes equivalence and exact growth; it does not independently supply zero exclusion.

## Required corrections and editorial observations

**Required mathematical corrections: none found.**

Two presentational clarifications may help future formalization but are not gaps:

- In Section 8, explicitly call the covariance an average over the integer period, since continuous-time fractional-part covariance has a slightly different kernel before balance is imposed.
- If applying the odd recurrence away from dyadic arguments, define $S_0=m(0)=0$ and use a harmless factor when comparing a floor with its real argument. The stated dyadic theorem is unaffected.

The ATG audit reports separately that its full modular-flat construction and the external ordinary spectral geometry were not newly kernel verified. The accepted written analytic argument does not change that status.
