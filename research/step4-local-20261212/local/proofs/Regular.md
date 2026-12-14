# A sharp signed-cost obstruction on the prime rows alone

The exact positive construction in Divisor §5 uses the prime-power set in its weights. Could a less oscillatory replacement get close enough without identifying those rows? There is a quantitative obstruction. It applies even when the kernel is required to dominate **only at prime powers**. No conditions whatsoever are imposed on coverage at the other integers.

## 1. Statement

Take either $f(y)=[y-1]_+$ for the Encabulator or $f(y)=\sqrt y[\log y]_+$ for the constant Weil entry, $y>0$. For each $x$ use arbitrary real weights $A_m$ for $1\le m\le x$. Write
$$
 C_n=\sum_{m\le x,\ n\mid m}A_m,\qquad
 e_n=C_n-f(x/n),\qquad S_f(x)=\sum_{n\le x}\Lambda(n) f(x/n).
$$
Require $e_n\ge0$ at prime powers. The excess of the divisor upper, its negative cost and its variation are
$$
 E_x=\sum_m A_m\log m-S_f(x)=\sum_n\Lambda(n)e_n,\qquad
 K_x=\sum_m[-A_m]_+\log m,\qquad
 V_a(x)=\sum_{ax\le m<\lfloor x\rfloor}|A_{m+1}-A_m|.
$$
The equality uses $\sum_{n\mid m}\Lambda(n)=\log m$. Define the continuous Möbius inverse and its signed cost by
$$
 h(y)=\sum_{d\le y}\mu(d)f(y/d),\qquad
 c_f=\int_1^\infty [-h(y)]_+\frac{dy}{y^2}.
$$

**Theorem.** On any sequence $x\to\infty$ with $E_x=o(x)$ and $V_a(x)=o(x^{5/6})$ for each fixed $0<a<1$,
$$
 \boxed{\quad\liminf\frac{K_x}{x\log x}\ \ge\ c_f>0 .\quad} \tag{1}
$$
This constant is sharp. The weights $A_m=h(x/m)$ attain the limit and give $E_x=0$ and $V_a(x)=O_a(1)$. Under RH the same lower bound holds with the weaker regularity requirement $V_a(x)=o(x/\log^2 x)$.

Thus a positive replacement of sufficiently small variation costs at least a constant times $x$ **in excess** for every sufficiently large $x$. Indeed if $K_x=o(x\log x)$, a subsequence with $E_x/x\to0$ contradicts (1). Both kernels need a smaller excess to prove their target by pointwise domination. For the unweighted ramp $G(x)=o(x)$ by dominated convergence in its signed expansion, since each nontrivial zero has real part below one. For the Weil entry $S_f(x)=4x+o(x)$ by the prime number theorem. A proposed proof of the cofinal upper by such covers would itself imply RH, so the stronger regularity obstruction applies to that proof strategy. The actual unweighted exact positive cover evades the unconditional variation hypothesis.

## 2. Passing from prime coverage to all rows in measure

Fix $a>0$ and clip the error to $r_n=\min(1,|e_n|)$. Its variation for $ax\le n\le x$ is $o(x^{5/6})$. In fact $C_n=\sum_{j\le1/a}A_{jn}$ with $A_m=0$ above $x$. On this range the variation of each subsequence is bounded by $V_a$ plus the possible jump $|A_{\lfloor x\rfloor}|$ at the upper end. The last jump is $O_a(1+V_a)$. To see this, the prime number theorem and $E_x=o(x)$ give a prime $p\in(\max(a,1/2)x,x]$ with $e_p\le1$. Then $A_p=C_p=f(x/p)+e_p=O(1)$. The monotone profile $f(x/n)$ has bounded variation on this range, and clipping the absolute value is 1-Lipschitz. This proof works also with the alternative variation assumption of §4.

We claim
$$
 \frac1x\sum_{ax\le n\le x} r_n\longrightarrow0. \tag{2}
$$
Use [Zaccagnini, Acta Arithmetica 84 (1998), p. 225](https://matwbn.icm.edu.pl/ksiazki/aa/aa84/aa8432.pdf#page=1) with $\varepsilon=0$ and length $H=x^{1/6}$. It gives
$$
 \sum_{t-H<p\le t}\log p\ \ge H/2
$$
for all $ax+2H\le t\le x$ except a set of measure $o_a(x)$. Indeed apply the mean-square estimate to the prime count on finitely many dyadic ranges from $ax$ to $x$ and use $\log p\sim\log t$. Put $r(t)=r_{\lfloor t\rfloor}$ and let $r_*(t)$ be the infimum of $r$ on $[t-H,t]$. The integral of $r-r_*$ is at most $H$ times the variation, by integrating the sum of jumps on each moving interval. Hence it is $o_a(x)$. But
$$
 \int_{ax+2H}^x r_*(t)\sum_{t-H<p\le t}\log p\,dt
 \le H\sum_{p\le x}r_p\log p\le H E_x.
$$
The lower bound outside the exceptional set and $0\le r_*\le1$ prove (2), allowing the $O(H)$ endpoint loss. This step uses no sign assumption at composite indices away from prime powers.

## 3. Rigidity and the sharp constant

Exact finite Möbius inversion gives
$$
 A_m-h(x/m)=\sum_{d\le x/m}\mu(d)e_{dm}.
$$
For $m\ge ax$ there are only $O_a(1)$ summands. Equation (2), applied to all the subsequences $dm$, gives
$$
 \sum_{ax\le m\le x}\min(1,|A_m-h(x/m)|)=o_a(x).
$$
Consequently the liminf in (1) is bounded below by
$\int_1^{1/a}[-h(y)]_+\,dy/y^2$. For detail, truncate the negative part at a constant greater than $1+\max_{[1,1/a]}|h|$. The difference of the truncated values is bounded by that constant times the clipped discrepancy. Also $\log m/\log x\to1$ uniformly on this range. Riemann summation with $m/x=1/y$ gives the assertion. Let $a\downarrow0$.

For the converse use $A_m=h(x/m)$. Divisor summation exactly inverts the kernel on all rows, and $h$ has finite variation on compact intervals. It suffices to control the tails of the integral and its Riemann sums. In both cases $h(y)\ll y/\log^2(2y)$ for $y\ge1$. Here is a justification using the classical [Mertens estimate](https://arxiv.org/abs/2208.06141) $M(y)=\sum_{n\le y}\mu(n)\ll_A y/\log^A(2y)$ for every fixed $A$.

* For $[y-1]_+$, $h(y)=y\sum_{d\le y}\mu(d)/d-M(y)$. Partial summation and $\sum\mu(d)/d=0$ prove the estimate, using $A=4$. The zero follows by absolute convergence of the partial-summation integral at one and the limit of $1/\zeta(s)$ from above.
* For $\sqrt y[\log y]_+$, summing absolutely through $\sqrt y$ costs $O(y^{3/4}\log(2y))$. Partial summation on the rest uses $|(d/du)f(y/u)|\ll \sqrt y\,u^{-3/2}(1+\log(y/u))$ and the same bound on $M$.

The small-$m$ tail in $K_x/(x\log x)$ is therefore bounded by a constant times $\sum_{m\le ax}1/(m\log^2(2x/m))\ll1/\log(2/a)$, by dyadic subdivision. This proves attainment. The integrals are strictly positive in both cases. The script check_divisor.py verifies $h(45705)<-1.25$ in the first case and $h(25)<-1.8$ in the second by rational enclosures. Continuity gives a negative interval in each case.

## 4. Finer obstruction if the cofinal upper were achieved

Assume RH here and $V_a=o(x/\log^2 x)$. We give the localization argument to make the logarithmic loss explicit. Write $T=\log x$ and use centered frequencies $i\gamma=\rho-1/2$. In distributions on $t>0$,
$$
 \sum_{n\ge1}\frac{\Lambda(n)}{\sqrt n}\delta_{\log n}(t)-e^{t/2}
 =-\sum_\gamma m_\gamma e^{i\gamma t}+O(e^{-5t/2})
 \qquad(t\ge1).
$$
Indeed apply $D_t^2-1/4$ to $e^{-t/2}G(e^t)$. The prime hinges give the atoms, the elementary constant times $e^{-t/2}$ is killed, and the trivial zeros give the displayed decaying remainder. Differentiation of the absolutely convergent zero series in distributions is valid. This identity concerns the actual unweighted primes used for testing coverage even when $f$ is the Weil kernel.

Fix an even smooth probability density $\phi$ on $[-1,1]$, take a fixed large $C$, and put $\delta=C(\log x)^2/x$. After convolution with $\phi_\delta(t)=\delta^{-1}\phi(t/\delta)$ the oscillatory contribution has squared integral over $I=[T+\log a,T]$ at most
$$
 \ll_{a,\phi}\delta^{-1}\log^2(2/\delta). \tag{3}
$$
For detail, majorize the interval by a translate of a fixed nonnegative smooth compact function. Its Fourier transform is $O_a((1+|u|)^{-2})$. The sum of the moduli of the smoothed coefficients with $\gamma\in[k,k+1)$ is $b_k\ll_\phi\log(2+|k|)(1+\delta |k|)^{-2}$ by the standard unit-interval zero count with multiplicity. The quadratic sum is bounded by a constant times $\sum_{k,l} b_k b_l/(1+|k-l|)^2\ll\sum_k b_k^2$, proving (3).

The smoothed atom mass is thus at least $\sqrt{ax}/2$ throughout $I$ except on measure $O_{a,\phi}(1/C)$, by the square bound and the size of the smoothed $e^{t/2}$. Shorten $I$ by $2\delta$ at both ends. Put $s(t)=r_{\lfloor e^t\rfloor}$ and use its infimum $s_*(t)$ over $[t-\delta,t+\delta]$. The integral error is at most $2\delta$ times the variation of $r$, hence $o_{a,C}(1)$. The integral of $s_*$ against the smoothed atom mass is bounded above by
$$
 \sum_{ax\le n\le x}r_n\,\frac{\Lambda(n)}{\sqrt n}
 \le E_x/\sqrt{ax}=o_a(\sqrt x).
$$
It follows that $\limsup\int_I s(t)\,dt\ll_{a,\phi}1/C$ after restoring the endpoints. Send $C\to\infty$ to prove (2) in the new range, using $dt=dy/y$ with $y=e^t$. The rest of the rigidity proof is unchanged.

This result identifies a quantitative cost for regular replacements. It leaves open genuinely oscillatory positive weights and methods that exploit signed cancellation with the full cost retained.
