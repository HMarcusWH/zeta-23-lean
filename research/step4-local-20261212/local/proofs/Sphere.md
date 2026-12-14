# A positive signed average on every scale and a finite pointwise bound

## 1. The two results

Write $w=\rho-1/2=\delta+i\gamma$ for centered nontrivial zeta zeros, counted with multiplicity. On the full constant Fourier mode, including the pole term, put
$$
 B(t)=\tfrac12 |t|H_{00}(|t|)
 =\sum_w \frac{e^{wt}-1}{w^2},\qquad B(0)=0.
$$
This is exactly $\Psi$ in [Suzuki, Theorem 1.1, equations (1.1) and (1.3)](https://arxiv.org/pdf/2206.03682#page=1). In particular $B$ is even. The function called $g$ in that paper has the opposite sign. Write
$$
 U(t)=\sum_w\frac{e^{wt}}{1/4-w^2},\qquad
 C=-\sum_w\frac1{w^2}=(\log\xi)''(1/2).
$$
Here $U$ is the signed Encabulator ramp after the elementary correction and the factor $e^{-t/2}$ in the matrix chapter for $t\ge0$, extended evenly. The identity for $C$ follows from the paired Hadamard product.

**All scales, with a specified average.** Put $a=3\,000\,175\,332\,800$. Let $(X,Y,Z)$ be uniform on the unit sphere in $\mathbb R^3$, with expectation $\mathbb E$. For $r\ge1/2$ use the probability average
$$
 \mathcal A_r f(L)=\frac{\mathbb E[e^{arX}f(L+rY)]}{\mathbb E[e^{arX}]}.
$$
For every $0\le L\le6\cdot10^{12}r$ the following bounds hold using published finite verification, without assuming RH.
$$
 \begin{aligned}
 \mathcal A_r B(L)&>5\cdot10^{-11},\\
 |\mathcal A_r B(L)-C|,\quad |\mathcal A_r U(L)|
 &\le0.111\exp(-2.6\cdot10^{-12}r).
 \end{aligned} \tag{1}
$$
This includes full width one through $L=3\cdot10^{12}$. For larger centers take full width $L/(3\cdot10^{12})$. The kernel changes with the radius. The lower bound uses the 350 certified zeros in §4. The convergence estimate needs only the indicated height and the elementary mass bound below.

**Without averaging.** Using the additional explicit density estimate in §3, the paper argument and integer checks give
$$
 B(L)>0\quad (0<L\le79.1),\qquad
 B(L)>10^{-4}\quad (0.1\le L\le79.1). \tag{2}
$$
The corresponding direct prime sum reaches $x=e^{79.1}>2.25\cdot10^{34}$. It was never enumerated out to that height. Neither (1) nor (2) asserts positivity of all matrix directions. The constants in (2) rely on a separately identified preprint.

## 2. Proof of the all-scale bounds

The two-sided zero count in the following elementary estimates counts each zero once with its multiplicity. The genus-one logarithmic derivative, reflection and expansion at one give
$$
 \sum_{\rho}\frac{1-\Re\rho}{|1-\rho|^2}
 =\frac{\xi'(1)}{\xi(1)}=1+\gamma_E/2-\tfrac12\log(4\pi)<1/20.
$$
Indeed in the logarithmic derivative of the genus-one product at 1 the constant at zero cancels half the sum by the functional equation and the real parts of the two reciprocal sums coincide. The alternating series rules out real zeros. Each orbit under reflection and conjugation contributes at least $1/(1+\gamma^2)$ even on the line. Hence $|\gamma|>\sqrt{19}>4$. Reflection also gives $\sum_{\rho}1/(1+\gamma^2)<1/10$, so $\sum_w\gamma^{-2}<0.11$. This bounds the absolute coefficient masses for both kernels because $|w|^2, |1/4-w^2|\ge\gamma^2$.

The transform $K_r(z)=\mathcal A_r(e^{z\cdot})(0)$ is
$$
 K_r(z)=\frac{\sinh(ru)/(ru)}{\sinh(ra)/(ra)},\qquad u^2=a^2+z^2 .
$$
For real $z$ rotate the sphere and use the uniform law of one coordinate on $[-1,1]$. Both sides are entire in $z$ by the even power series, proving the identity also for complex $z$. The quotient at $u=0$ has the removable value. Compact support and the absolute mass bounds permit all termwise integrations.

[Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2) place all sites through $a$ on the line. Consider the rest with $|\gamma|>a$ and take $\Re u\ge0$. If $p=(\Re u)^2$ then
$$
 p^2-(a^2+\delta^2-\gamma^2)p-\delta^2\gamma^2=0.
$$
The positive root is nonincreasing in $\gamma^2$ since $p\ge\delta^2$, or by evaluating the polynomial at the root for $|\gamma|=a$. Thus $p\le\delta^2+a|\delta|$, whence $\Re u<1.3\cdot10^6$. The case $\delta=0$ gives $p=0$ directly. By the integral formula for the numerator and $ra>1$,
$$
 |e^{wL}K_r(w)|\le3ra\exp\{L/2-r(a-1.3\cdot10^6)\}
 \le 3ra e^{-1.7\cdot10^8 r}<10^{-20}e^{-10^7r}.
$$
The constants $-1/w^2$ in $B$ have positive real part, so they can be dropped in a lower bound. This estimate charges only the variable term.

For a verified line zero, $u=\sqrt{a^2-\gamma^2}$ is real and $0<K_r(i\gamma)\le1$. The function $F_r(v)=\log(\sinh(rv)/(rv))$ increases for $v>0$ with $F'_r(v)=r\coth(rv)-1/v\ge r-1/v$. Comparing with the value at $|\gamma|=4$ and integrating this derivative over $[\sqrt{a^2-16},a]$ gives
$$
 -\log K_r(i\gamma)\ge (r-1/(a-1))\,8/a>2.6\cdot10^{-12}r.
$$
Together with the tail and absolute mass bounds this proves the second line of (1). For each of the 350 positive ordinates in §4, $|\gamma|<680$ and $u>a-1$. The same calculation gives $-\log K_r(i\gamma)\ge x=0.49\gamma^2/(2a)$ with $0<x<10^{-6}$. The pair contributes at least
$$
 \frac{2(1-K_r(i\gamma))}{\gamma^2}\ge\frac{2(1-e^{-x})}{\gamma^2}
 \ge\frac{0.99\cdot0.49}{a}.
$$
Every other verified pair is nonnegative. Multiplication by 350 and subtraction of the tail cost give the first line of (1).

The reason for the gain also limits its use. The tilt suppresses every possible high off-axis contribution even if such a quartet exists. A signed mean of $U$ can therefore be small without control of its positive part. Removing the average, keeping a single radius as $L\to\infty$, or interchanging the positive part and the integral would require new estimates.

## 3. Proof of the unsmoothed interval using zero density

Set $H=3\cdot10^{12}$ and write $s_i=i/10^4$, $0\le i\le5000$. For $s\ge0$ let $M(s)$ be the sum of $1/\gamma^2$ over zeros with $\gamma>H$ and $\delta\ge s$. Include multiplicity. Only off-line quartets can contribute negatively. For each with $\delta>0$ and $\gamma>H$ the constant terms have positive real part and the variable part has modulus at most $2(e^{\delta L}+1)/\gamma^2$. Therefore for $0\le L\le b$ the total adverse contribution is bounded by
$$
 E(b)=4M(0)+2\sum_{i=0}^{4999}M(s_i)(e^{s_{i+1}b}-e^{s_i b}). \tag{3}
$$
For each right zero sum all increments with $s_i\le\delta$ to dominate $e^{\delta b}-1$. This avoids charging overlapping density tails at their full price.

Use [Chourasiya and Simonič, arXiv:2507.15184v2, Corollary 1 and Table 1, p. 2](https://arxiv.org/pdf/2507.15184#page=2). For $T\ge H$, $\sigma=1/2+s_i$, $\alpha=3(1-\sigma)/(2-\sigma)$, their bound for positive-ordinate zeros up to $T$ with $\Re\rho\ge\sigma$ is at most
$$
 A_i T^\alpha(\log T)^{2+\alpha}+16(\log T)^2.
$$
For $0\le i<5000$, $A_i$ is column $B_1$ in the row beginning at $\lfloor32\sigma\rfloor/32$. Indeed $(7-5\sigma)/(2-\sigma)=2+\alpha$ and $9.461+167.8/\log H<16$. We use the tabulated result as an input, without independently proving its constants.

Put $x=\log H$, $c=28.72$, $C_1=28.73$, so $c<x<C_1$ and $\log x<3.36$. Integrating the count against $2T^{-3}$ from $H$ to infinity overcounts the required tail. Since $\log T\le x(T/H)^{1/x}$ there, we get
$$
 M(s_i)\le\frac{2C_1^2}{H^2}\left(
 \frac{A_i e^{32.09\alpha}}{2-\alpha-(2+\alpha)/c}
 +\frac{16}{2-2/c}\right). \tag{4}
$$
For each accepted low positive pair the exact contribution is $2(1-\cos(\gamma L))/\gamma^2$. Every omitted line pair is nonnegative. The directed cover in §4 proves their partial sum exceeds (3) by more than $10^{-4}$ on $[0.1,79.1]$. At the final upper endpoint the tail allowance is $0.031084688425$.

For $0<L\le0.1$ the prime sum is empty. The direct formula in Matrix §4, equivalently Suzuki's (1.1) after separating its first exponential, gives
$$
 B(L)\ge L\left[2-2.7+\sum_{m=1}^{5}\left(\frac1{2m+1/2}-0.05\right)\right]>0.
$$
Here $1-e^{-x}\ge x-x^2/2$ for $x\ge0$ and $(\gamma_E+\log(8\pi))/2+\pi/4<2.7$ by $\gamma_E<0.6$, $\pi<22/7$, $\log(8\cdot22/7)<3.225$. This completes (2).

## 4. Directed checks and reproducibility

Run `python3 -IB verify_ordinates.py` and `python3 -IB verify_sign.py` from `../native`. Use both checks on the same `guesses.txt`. The ordinates are proposals rounded to micro-units using mpmath. Their original order numbers and the completeness of the list are irrelevant.

**Line brackets.** Each integer $q$ proposes the interval $[(q-10)10^{-6},(q+10)10^{-6}]$ within $(10,680)$. The script checks disjointness. At each endpoint $t$ put $s=1/2+it$, $N=400$. The Euler–Maclaurin approximation used is
$$
 \sum_{n<N}n^{-s}+N^{-s}\left(\frac N{s-1}+\frac12+
 \sum_{j=1}^{20}\frac{B_{2j}(s)_{2j-1}}{(2j)!N^{2j-1}}\right).
$$
Here $(s)_k$ is the rising factorial. The periodic Bernoulli bound gives remainder at most $|B_{40}|700^{40}\sqrt N/(40! N^{40}\cdot39.5)<10^{-18}$. The parenthesis is evaluated by exact complex rational arithmetic and has modulus below 44 by summing absolute values.

The fixed grid unit is $10^{-24}$. Correctly rounded Decimal natural logarithms at precision 42, rounded to the grid, have error below one unit. Integer square root gives the same accuracy for inverse square roots. The Machin alternating sums check the rounded $2\pi$. Reducing $-t\log n$ uses fewer than 700 periods and introduces under 1500 grid units of angle error including the original logarithm error. The reduced absolute angle is below four. The power recurrence for each Taylor coefficient through degree 45 incurs at most $e^4$ grid units by summing propagated rounding errors. The degree-45 remainder is at most $4^{46}/46!<10^{-29}$. Thus the error in each trigonometric component is below $10^{-19}$, and the total real and imaginary component errors after the 400 terms, final multiplier and remainder are below $10^{-14}$ each. The integer check includes these errors in the strict negative dot product of the two endpoint zeta values.

To see why that dot product suffices, the functional equation gives a real continuous $e^{i\theta(t)}\zeta(1/2+it)$ with $\theta'(t)=\Re\psi(1/4+it/2)/2-(\log\pi)/2$. The digamma series
$$
 \psi(z)=-\gamma_E+\sum_{n\ge0}\frac{z-1}{(n+1)(n+z)}
$$
gives $|\theta'|<1000$ in this interval, using $|z-1|<341$ and $\sum_{n\ge0}((n+1)(n+1/4))^{-1}\le5$. The phase change over each bracket is below $0.02$. A negative dot product forces opposite signs of the real continuous function, hence a zero. This argument needs no simplicity assumption.

**Continuum cover.** The second checker evaluates (4) with rational bounds and correctly rounded Decimal exponentials at precision 80. Each exponential argument, between zero and 33, is rounded upward by adding $10^{-60}$ after division. The code rounds its value upward on the $10^{-40}$ grid. In (3) it propagates an upper multiplier $R\ge e^{b/10^4}$ from $V_0=1$, rounding $V_{i+1}\ge RV_i$ upwards. This also bounds the increments since $V_{i+1}-V_i\ge (R-1)V_i$. All mass and tail charges round up.

For a time cell $[l,h]$ in $10^{-9}$ units take the lower integer midpoint $m$. In $10^{-15}$ angle units reduce $qm$ to the nearest multiple of $6283185307179586$. Subtract $10000+q(h-m)+10h$ from the absolute residual and clip below at zero. This gives a lower bound on distance to $2\pi\mathbb Z$ throughout the cell. The first allowance covers the period error for fewer than 10,000 periods. Round the distance down to $10^{-4}$ in radians and lower-bound $1-\cos$ by its polynomial through degree 12 with each term rounded down on the $10^{-12}$ grid. The alternating remainder is nonnegative. Divide by the upper squared ordinate and round down. Once a partial sum beats the tail plus $10^{-4}$ the entire cell is certified. Otherwise bisect. The run accepted 746 leaves, with at most ten bisections below each starting interval. No interpolation between sampled signs is assumed.

These are paper bounds with executable arithmetic checks. They use finite zero verification and, in (2), a specific density result. They give no independent full-range upper for the unsmoothed sign or the unsigned positive-part energy.
