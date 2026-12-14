# A cofinal upper suffices for the actual unweighted ramp

**Result for Step 4.** For the Encabulator's unweighted ramp, either of the two proposed upper bounds is sufficient along **any unbounded sequence** of power windows. Even the choice of sequence may depend on the exponent loss. The argument below proves ordinary limits without additive floors. The special spectral expansion of this ramp is essential. Positive mass in arbitrary densities could fall entirely between the chosen windows, as observed in the Encabulator study.

## 1. Exact rates

Use the [unweighted ramp](https://github.com/HMarcusWH/Riemann-Encabulator-2/blob/17da209ab139cbec3857474d0581d849d62e5606/companions/discovery/analysis/RAMP.md) with the normalization in the Encabulator study, zeta chapter §6. Write $\gamma_E$ for Euler's constant, $[z]_+=\max(z,0)$ and
$$
 G(x)=\sum_{n\le x}\Lambda(n)(x/n-1)-x\log x+(1+\gamma_E)x,\qquad
 J_r(a,b)=\int_a^b [G(x)]_+^r\frac{dx}{x^2}.
$$
Set $a_j=2^{2j}$, $b_j=2^{3j}$, $\Theta=\sup_\rho\Re\rho$ over the nontrivial zeta zeros, and $\Delta=\Theta-1/2$. Both integrals are strictly positive for all sufficiently large $j$. Their exact rates are
$$
 \boxed{\quad
 \lim_{j\to\infty}\frac{\log J_1(a_j,b_j)}{\log a_j}=\Theta-1,\qquad
 \lim_{j\to\infty}\frac{\log J_2(a_j,b_j)}{\log b_j}=2\Theta-1.\quad} \tag{1}
$$
Neither simplicity nor a rightmost zero is required. In particular RH is equivalent to each of the following statements separately.

* For every $\epsilon>0$ there are arbitrarily large $j$ with $J_1(a_j,b_j)\le a_j^{-1/2+\epsilon}$.
* For every $\epsilon>0$ there are arbitrarily large $j$ with $J_2(a_j,b_j)\le b_j^\epsilon$.

In the original scales one can equally require $J_1\le C\,2^{-j}$ or $J_2\le Cj$ at arbitrarily late indices with one fixed $C$. The forward bounds follow from the explicit formula below. If RH fails, each bound fails at **every sufficiently large index**. The implication needs an infinite argument proving the upper along a cofinal set. No number of finite examples provides it.

## 2. A positive averaging argument

Use natural logarithms and let $F(t)=e^{-t/2}G(e^t)$. The signed formula from the Encabulator zeta chapter is
$$
 F(t)=\sum_w c_w e^{wt}+O(e^{-t/2}),\qquad
 w=\rho-\tfrac12,\qquad c_w=\frac{m_\rho}{\rho(1-\rho)},\qquad
 \sum_w|c_w|<\infty. \tag{2}
$$
Here $m_\rho$ denotes multiplicity and there is one term per distinct site. Indeed the signed Mellin transform of $G$ is $-(\zeta'/\zeta)(s)/(s(s-1))-(s-1)^{-2}+(1+\gamma_E)/(s-1)$. The poles at one cancel. In the genus-one logarithmic derivative, partial fractions give the zero terms in (2), and the rest of $G(x)$ is $\log(2\pi)-\sum_{m\ge1}x^{-2m}/(2m(2m+1))$. This can also be checked by taking Mellin transforms on $\Re s>1$ and using uniqueness. There are no real sites by the alternating series. The spectrum is conjugation invariant, locally finite, and $|\Re w|\le1/2$.

For an integer $q\ge2$ fixed before sending $t$ to infinity, put
$$
 p=\lceil4t\rceil+\lfloor\sqrt t\rfloor,\quad
 M_q(w)=q\int_0^{1/q}e^{wu}\,du,\quad
 d_q(w)=\Re w+4\log|M_q(w)|,\quad D_q=\sup_w d_q(w).
$$
A zero multiplier has score $-\infty$. Let $\nu_{p,q}$ be the law of the sum of $p$ independent uniforms on $[0,1/q]$. It has support in $[0,p/q]$ and density at most $q$ by convolution. Define the signed averages
$$
 S_q(t,k)=\int F(t+k/q+u)\,d\nu_{p,q}(u),\qquad
 \mathcal K_q=\{m\,2^l: 0\le m\le5,\ 0\le l\le\lceil2\log_2 q\rceil,\ m,l\in\mathbb Z\}.
$$
The order $p$ is the same at every shift, determined by $t$ alone. The following limit holds for every sufficiently large fixed $q$.
$$
 \boxed{\qquad
 \lim_{t\to\infty}\frac{\log\max_{k\in\mathcal K_q}[S_q(t,k)]_+}{t}=D_q,
 \qquad \lim_{q\to\infty}D_q=\Delta .\qquad} \tag{3}
$$

**Proof.** The bound $|M_q(w)|\le e^{1/(2q)}$ gives $D_q\le\Delta+2/q$. Each fixed site has $M_q(w)\to1$, giving the lower limit by taking a supremum after passage to the limit. In particular $D_q>-1/4$ for large $q$. For $w=\delta+i\gamma$ with $|\gamma|\ge\pi q$,
$$
 |M_q(w)|\le (1+e^{1/(2q)})/\pi
$$
by direct integration. Hence $d_q(w)<-1/2$ there for all sufficiently large $q$. The maximum is achieved among finitely many sites with $0<|\gamma|<\pi q$ and there is a strict gap to all nonmaximizers.

Among the maximizing sites choose largest $|M_q|$. This picks a single conjugate pair. Equality of both score and modulus forces equal real part. For fixed real part,
$$
 |M_q(\delta+i\gamma)|^2=q^2\int_0^{1/q}\int_0^{1/q}
 e^{\delta(u+v)}\cos(\gamma(u-v))\,du\,dv
$$
is strictly decreasing for $0<\gamma<\pi q$, by pointwise strict decrease off the diagonal. Denote the selected positive ordinate site by $w_*=\delta_*+i\gamma_*$.

By (2) and absolute convergence,
$$
 S_q(t,k)=\sum_w c_w e^{w(t+k/q)} M_q(w)^p+O(e^{-t/2}).
$$
The two selected terms have combined value
$$
 2|c_*|e^{D_qt}|M_q(w_*)|^{p-4t}e^{\delta_* k/q}
 \cos(\theta_t+\gamma_* k/q)
$$
for a common phase $\theta_t$. The quantity $p-4t=\sqrt t+O(1)$ makes every other tied term smaller in modulus by $O_q(e^{-c_q\sqrt t})$ relative to the selected amplitude, with $c_q>0$ whenever there are competitors tied on the first score. The gap for the remaining sites, the uniform upper bound for $|M_q|$, absolute summability and finiteness of the shift set bound their sum by $O_q(e^{(D_q-c'_q)t+O_q(\sqrt t)})$ for some $c'_q>0$. The elementary error is also negligible.

It remains to ensure a positive cosine. Put $\alpha=\gamma_*/q\in(0,\pi)$. For $\alpha\ge2\pi/3$, the three phases $0,\alpha,2\alpha$ have every circular gap strictly below $\pi$. Otherwise double $\alpha$ until the first value $\alpha'$ in $[\pi/3,2\pi/3)$. This uses at most $\lceil2\log_2 q\rceil$ doublings for large $q$, since the nonzero ordinates have a positive minimum absolute value. The phases $m\alpha'$ for $0\le m\le5$ have every gap at most $2\pi/3$, by using the initial segment up to $\lfloor 2\pi/\alpha'\rfloor$ with a duplicate endpoint discarded if necessary. Thus some allowed shift has cosine bounded below by a strictly positive constant depending on $q$ alone. The radial factors $e^{\delta_*k/q}$ are bounded above and below by positive constants at fixed $q$. This proves (3), including eventual strict positivity.

## 3. Returning to the two power windows

Set $A=\log a_j$, $B=\log b_j=3A/2$. Exactly
$$
 J_1=\int_A^B e^{-t/2}[F(t)]_+\,dt,\qquad
 J_2=\int_A^B [F(t)]_+^2\,dt. \tag{4}
$$
By (2), $|F(t)|\ll e^{\Delta t}$, giving $\limsup$ at most $\Delta-1/2$ and $2\Delta$ respectively, with a possible factor $B-A$ at a zero exponent.

For $J_1$ take $t=A$. At fixed $q>8$ all the averages of §2 fit inside $[A,B]$ eventually, since $p/q=(4/q+o(1))A$ and the shifts are bounded independently of $A$. Put $U=t+\max\mathcal K_q/q+p/q$. The density bound gives
$$
 J_1\ge q^{-1}e^{-U/2}\max_{k\in\mathcal K_q}[S_q(t,k)]_+ .
$$
Thus the lower rate divided by $A$ is at least $D_q-1/2-2/q$ for every sufficiently large fixed $q$.

For $J_2$ instead take $t=B/(1+5/q)$. For $q>10$ the left endpoint exceeds $A$, and $U\le B$ eventually. Jensen's inequality for the square of the positive part yields
$$
 J_2\ge q^{-1}\max_{k\in\mathcal K_q}[S_q(t,k)]_+^2 .
$$
The lower rate divided by $B$ is at least $2D_q/(1+5/q)$. Now send $q\to\infty$ in both results. This proves (1).

A smaller sufficient test follows from (3). For arbitrarily large integers $q$, find arbitrarily late integers $t$ at this fixed $q$ such that **each** of the at most $6(1+\lceil2\log_2q\rceil)$ signed averages is $\le1$. Under RH all $|M_q(i\gamma)|<1$, since $\gamma\ne0$, and dominated convergence gives $S_q(t,k)\to0$ for fixed $q,k$. Conversely, if $\Delta>0$ then $D_q>0$ for all large $q$ and the maximum tends to infinity for each such $q$. This test does not require resolving the sign changes of $G$ inside any integration cell. Each average uses the exact density
$$
 \frac{q^p}{(p-1)!}\sum_{l=0}^{p}(-1)^l\binom pl (u-l/q)_+^{p-1}
$$
for $p\ge2$, by iterated convolution. After splitting at these knots and at the log prime-power events, every integral is a finite sum of exponential-polynomial integrals. The number of prime powers and the required precision can still be large. The criterion supplies no general bound on the averages.

## 4. Arithmetic and spectral handoffs

**Fixed weighted S1.** A separate application covers the actual [weighted profile](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/New/Endgame/PrimeError.lean). Fix an allowed prime $d$. Put $F_d(t)=e^{t/2}R_{d,18480}(e^t)$. In the signed formula of [Continuation S12, §2](../advances/study/continuation/S12.md) this replaces $m_\rho$ by $(U(\rho)-V_d(\rho))/3840$ and the elementary error by $O_d((1+t)e^{-t/2})$. Remove every canceled site. Assume the real signed coefficients above $b>1/2$ are nonnegative, as ensured by the stated avoidance at height zero. If $\Theta_d$, the supremum of surviving real parts, exceeds $b$, (3) and the energy part of (4) yield
$$
 \lim_{Y\to\infty}
 \frac{\log\int_Y^{Y^{3/2}} [R_{d,18480}(x)]_+^2\,dx}{\log Y}
 =3(\Theta_d-1/2).
$$
Indeed the high-score winner eventually lies strictly right of $b$, since every real part $\le b$ gives score at most $b-1/2+2/q$. A real winner has positive coefficient and positive multiplier, so no phase shift is needed. The comparison of equal moduli also works at ordinate zero. For the other direction, $\Theta_d\le b$ gives the upper $O_d(Y^{3(b-1/2)})$ directly. With $b=1/2+\kappa/3<1$, this recovers the cofinal threshold for the same fixed $d$. The first-moment proof gives the analogous rate $\Theta_d-1$ with $[R_d]_+\,dx/x$ on this window in the obstructed case. The unweighted experiment cannot supply a fixed-prime avoidance or weighted upper by substituting its data.

**Native spectral form.** For any fixed real smooth pole-neutral $g$ on a compact interval with nonzero transform at every off-axis centered site and its negative, write $W$ for the canonical pairing and $\tau_tg(u)=g(u-t)$. The same averaging argument applies to
$$
 F_g(t)=W(\tau_tg,g)=\sum_w m_w\widehat g(w)\widehat g(-w)e^{wt},\qquad
 \widehat g(w)=\int g(v)e^{-wv}\,dv,
$$
by negation symmetry. The coefficients are absolutely summable by integration by parts and the zero count. The choice from Packet §1 has the stated visibility. Under RH all fixed-$q$ averages tend to zero by the same dominated convergence argument. If RH fails the winning off-axis pair is visible and the maximum of the averages tends to infinity for every sufficiently large fixed $q$. Averaging now takes place on one real vector $\int \tau_{t+k/q+u}g\,d\nu_{p,q}(u)$ paired with $g$, with $L^2$ norm at most $\|g\|_2$. Thus the signed one-sided cofinal test also works for a purely spectral input. Physical norm control alone gives no upper for this mixed Weil pairing. None of the equivalences proves the missing Step 4 estimate.
