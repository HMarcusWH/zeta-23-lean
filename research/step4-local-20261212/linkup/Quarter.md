# A single scalar on fourth powers

**The test.** For integers $m\ge1$ put
$$
 P(t)=\sum_{n\le e^t}\frac{\Lambda(n)}{\sqrt n}(t-\log n),
 \qquad t_m=4\log m,\qquad d_m=[P(t_m)-4m^2]_+.
$$
Only a sum over prime powers through $m^4$ occurs. The formula has no gamma constant, auxiliary prime, determinant or fitted lattice. Under the canonical explicit formula the following are equivalent.

1. RH.
2. There are arbitrarily large integers $N$ with $P(4\log m)\le4m^2$ for every integer $N\le m\le\lceil N^{3/2}\rceil$.
3. For each $\eta>0$ there are arbitrarily large integers $N$ with $\sum_{m=N}^{\lceil N^{3/2}\rceil}d_m^2/m\le N^\eta$.
4. For each $\eta>0$ there are arbitrarily large integers $N$ with $\sum_{m=N}^{\lceil N^{3/2}\rceil}[-B(t_m)]_+^2/m\le N^\eta$, where $B(L)=L H_{00}(L)/2$ is the constant Fourier mode of the **full** physical Weil form.

Thus 4 is a native spectral version. It uses only one entry at each of the indicated apertures. Its aperture still varies. The zero-side identity in [Matrix §3](Matrix.md) identifies $B$ with $\Psi$ in [Suzuki, Theorem 1.1 and (1.3)](https://arxiv.org/pdf/2206.03682#page=1). The sign convention is important. The formula for $B$ and the idea of using its sign have prior literature. The argument here deals with the sampled, cofinal, approximate version and the normalization of the two projects.

## 1. Why the sampling works

By [Matrix §4](Matrix.md),
$$
 B(t)=4e^{t/2}-P(t)-4-kt+R(t),\qquad
 k=\tfrac12(\gamma_E+\log(8\pi))+\pi/4,\qquad
 0\le R(t)=\sum_{l\ge1}\frac{1-e^{-(2l+1/2)t}}{(2l+1/2)^2}<1
$$
for $t\ge0$. Under RH the zero series for $B$ is a sum of nonnegative terms $(1-\cos(\gamma t))/\gamma^2$. Thus 1 gives 2, which gives 3. The two positive parts in 3 and 4 differ by $O(1+\log m)$, so their weighted norms differ by $O((1+\log N)^{3/2})$. Halving the allowed exponent and increasing the lateness threshold gives equivalence of 3 and 4.

The function $P$ is convex in $t$, since each prime-power event contributes a positive multiple of a hinge. On $[t_m,t_{m+1}]$ replace it by the chord, which bounds it from above. The chord error for $4e^{t/2}$ is at most
$$
 \tfrac18(t_{m+1}-t_m)^2 (m+1)^2\le8 ,
$$
since the second derivative is $e^{t/2}$ and $t_{m+1}-t_m\le4/m$. Consequently
$$
 [-B(t)]_+\le d_m+d_{m+1}+12+kt .
$$
Squaring and integrating over $[T,3T/2]$, $T=4\log N$, gives
$$
 \int_T^{3T/2}[-B(t)]_+^2\,dt\ll
 (1+\log N)^3+\sum_{N\le m\le\lceil N^{3/2}\rceil}d_m^2/m .
$$
The last cell only needs its included right endpoint.

If RH fails, apply the averaging proof of [Cofinal §§2–3](Cofinal.md) to $-B(t)$. Its exponential coefficients are $-m_w/w^2$ at each distinct centered zero, all nonzero and absolutely summable. The extra constant is bounded. In the obstructed case the maximal score $D_q$ tends to $\Delta>0$, so that constant is negligible for all sufficiently large fixed $q$. The lower bound there gives
$$
 \lim_{T\to\infty}\frac{\log\int_T^{3T/2}[-B(t)]_+^2dt}{3T/2}
 =2\Delta>0.
$$
The upper rate follows from summability. Thus 3 implies 1. This also proves that the weighted sum in 3 has ordinary logarithmic exponent $12\Delta$ relative to $N$ when RH fails, by the pointwise upper $d_m\ll 1+m^{4\Delta}$. Condition 2 is a finite arithmetic check for each chosen $N$. It does not explain why good $N$ should be unbounded.

## 2. A positive smoothing law with an explicit finite height

We now **add** the [Platt–Trudgian height verification](https://arxiv.org/pdf/2004.09765#page=2) and the elementary tail bound in [Finite §1](Finite.md). Put
$$
 H=3\cdot10^{12},\quad h=5/(2H),\quad p=24,\quad
 V=V_1+\cdots+V_p,\quad V_i\ \text{independent uniform on }[-h,h].
$$
Write $M(w)=\mathbb E e^{wV}$. At $|\Im w|\ge H$, $|\Re w|\le1/2$ we have $|M(w)|\le4^{-p}$. For a single uniform factor the purely imaginary transform has modulus $|\sin y|/y$ for $y=h|\Im w|\ge5/2$. This is below $.245$. Indeed on $[2.5,\pi]$ use monotonicity and $\sin(\pi-2.5)<.60$, on $[\pi,4.1]$ use $(y-\pi)/y$, and beyond use $1/y$. The real displacement changes the single transform by at most $e^{h/2}-1<.001$. Independence gives the claim.

Write $Z=\mathbb E e^{V/2}=\mathbb E e^{-V/2}\ge1$. Since $\mathbb E V=0$ and $\mathbb E V^2=ph^2/3$, Taylor's theorem gives
$$
 4(Z-1)\le C_0,\qquad
 \mathbb E(V e^{V/2})/Z\le C_0,\qquad
 C_0=e^{ph/2}\,ph^2/6 .
$$
For the second inequality bound $V(e^{V/2}-1)$ pointwise. With $T_0=9\cdot10^{-12}$,
$$
 C_0+T_0\,4^{-p}<\epsilon,\qquad \epsilon=2.9\cdot10^{-24}. \tag{1}
$$

## 3. A finite signed bound through ten trillion

For $t\ge ph$, convexity gives $P(t)\le\mathbb E P(t+V)$. In the series for $\mathbb E B(t+V)$ the verified zeros give a nonnegative contribution pointwise before averaging. For unverified sites use $|w|^{-2}\le|\Im w|^{-2}$, the high transform bound, and [Finite (2)](Finite.md). Thus
$$
 P(t)-4e^{t/2}\le -3-kt+T_0+\epsilon e^{t/2}.
$$
At $t=4\log m$ the right side is negative throughout $2\le m\le10^{13}$. It is convex in $\log m$, so check the two endpoints using $k>2.5$ and $\log(10^{13})>29$. The case $m=1$ is immediate. Therefore $d_m=0$ for **every** $m\le10^{13}$. This establishes the prime inequality, with its elementary allowance. It does not give the sign of $B$ throughout that range.

## 4. A stronger finite bound for the Encabulator itself

For $x\ge e^{ph}$ give $V$ the tilted probability law $e^{-V/2}/Z$ relative to its original law. Then $xe^V$ has mean $x$. The function $G(x)+x\log x$ is convex in $x$ since its nonaffine terms are positive hinges. Jensen gives
$$
 G(x)\le Z^{-1}\mathbb E(e^{-V/2}G(xe^V))
    +x Z^{-1}\mathbb E(V e^{V/2}).
$$
In the explicit formula for $G$, the constant and negative trivial terms give at most $\log(2\pi)$ in the tilted average. The verified zeros give at most $.047\sqrt x$ in modulus by [Finite §3](Finite.md). Each remaining coefficient $1/(\rho(1-\rho))$ has modulus at most $|\Im\rho|^{-2}$. Its multiplier after tilting is $M(\rho-1/2)/Z$, of modulus at most $4^{-p}$. Using (1) gives a genuine pointwise upper for the original ramp,
$$
 \boxed{[G(x)]_+\le 1.84+.047\sqrt{x}+2.9\cdot10^{-24}x.} \tag{2}
$$
This bound holds also on $1\le x<e^{ph}$ directly from the first cell $G(x)=(1+\gamma_E-\log x)x$.

Integrating (2) and using the triangle inequality for the second norm gives, with $a=2^{2j}, b=2^{3j}, D=j\log 2$,
$$
 \begin{aligned}
 \sqrt a\,J_1&\le 1.84(1-a/b)/\sqrt a
   +.094(1-\sqrt{a/b})+\epsilon\sqrt a\, D,\\
 \sqrt{J_2}&\le1.84\sqrt{1/a-1/b}+.047\sqrt D+\epsilon\sqrt{b-a}.
 \end{aligned}
$$
The rational guards give
$$
 \boxed{J_1<2^{-j}\ (1\le j\le72),\qquad J_2<j\ (1\le j\le54).}
$$
These improve [the local mean-square estimates](Finite.md) using the extra convexity of the specific ramps. Both proofs are analytic. No list extending to $2^{216}$ was enumerated. The term $\epsilon x$ eventually dominates $\sqrt x$. Removing its effect at arbitrarily large scales is exactly what these finite estimates leave open.
