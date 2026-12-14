# One determinant at unbounded translation distances

**Independent result.** This test has two parameters. For $20\le q\le 2.4\cdot10^{12}$ it gives a strictly positive lower bound at every integer $n\ge20\,000$ and every real displacement $0\le t\le n$. The size $n$ has **no upper cutoff**. A separate exact theorem shows what it would take to remove the upper cutoff on $q$.

The original idea was to use the [phase averages](../../linkup/CombEnergy.md) at several translations to avoid missing a cosine. Here two distinct modulations make one complex mixed entry suffice. Each modulation preserves an actual line frequency for its own diagonal. They split conjugate partners in the mixed entry. This avoids an interpolation grid, density estimate and phase search. The price is a support radius growing as $n/q$ at fixed $q$. The [shrinking support theorem](Shell.md) has a different advantage.

## 1. Explicit compact vectors

Use the physical pairing and transform of [Shell §1](Shell.md). Fix one line ordinate $a$ and one line ordinate $b$ in the two disjoint [Pair §1 brackets](Pair.md), in increasing order. For definiteness take the least ordinate in each closed bracket. **Use these ordinates exactly**, with $14<a<15$, $21<b<22$ and $6<b-a<8$. A fixed rounded decimal would lose the permanent diagonal contribution.

Let $q\ge20$ be real, $n\ge20\,000$ an integer, $p=n+\lfloor\sqrt n\rfloor$. Write $\nu_d$ for uniform probability on $[-d,d]$. Set
$$
 f=\nu_{1/q}^{*p}*\mathop{*}_{l\ge1}\nu_{2^{-l}/q},
 \qquad g_c(u)=(\partial_u^2-1/4)\big(e^{icu}f(u)\big)
 \quad(c=a,b).
$$
The last convolution is the law of an absolutely convergent sum and has a smooth density by the Fourier decay of every finite initial product. Both vectors are smooth and kill both poles exactly. Form the Hermitian Weil matrix $A_{q,n}(t)$ of $\tau_{-t}g_a,g_b$. A common translation puts them inside $[0,t+2(p+1)/q]$. Complex tests use the Hermitian extension of the real form. A negative complex quadratic value gives a negative value on at least one of the real and imaginary parts.

The uniform theorem is
$$
 \boxed{\lambda_{\min} A_{q,n}(t)>10^{-36}
 \quad(20\le q\le2.4\cdot10^{12},\ n\ge20\,000,\ 0\le t\le n).} \tag{1}
$$
The exact criterion for the **same family** is
$$
 \boxed{\text{RH}\ \Longleftrightarrow\
 \text{for arbitrarily large fixed integers } q,\quad
 \det A_{q,n}(n)\ge-1\text{ for arbitrarily large integers }n.} \tag{2}
$$
At each pair of parameters this is just one determinant. Section 6 proves that swapping these quantifiers already gives a true statement independently of the arithmetic route. A proof of the reversed condition alone does not establish (2).

## 2. The two line terms and the whole remaining spectrum

At a centered site $w=\delta+i\gamma$ put
$$
 M_c(w)=\frac{\sinh((w-ic)/q)}{(w-ic)/q},\qquad
 R_c(w)=\prod_{l\ge1}\frac{\sinh(2^{-l}(w-ic)/q)}{2^{-l}(w-ic)/q},
 \qquad T_c(w)=M_c(w)^p R_c(w)
$$
with removable values filled by one. The transform is $(w^2-1/4)T_c(w)$. Its value at $-\bar w$ after conjugation is identical. The contribution with multiplicity $m_w$ to the matrix is therefore
$$
 m_w(w^2-1/4)^2
 \begin{pmatrix}
 T_a(w)^2 & e^{wt}T_a(w)T_b(w)\\
 e^{-wt}T_a(w)T_b(w)&T_b(w)^2
 \end{pmatrix}. \tag{3}
$$
Each site on the line contributes a positive rank-at-most-one matrix. At $ia$ and $ib$ the two column vectors, before multiplying by the positive amplitudes, are
$(e^{iat},z)$ and $(ze^{ibt},1)$ with $z=T_b(ia)=T_a(ib)$ real. Their determinant has modulus at least $1-z^2$. The sum of the two outer products has trace at most four, so its smaller eigenvalue is at least $(1-z^2)^2/4$. The two amplitudes $(\gamma^2+1/4)^2$ both exceed $10^4$.

Put $x=(b-a)/q$. In the range of (1), $0<x\le0.4$, hence $0<\sin(x)/x\le1-x^2/7\le 1-d$ with $d=8\cdot10^{-25}$. Therefore
$$
 1-z^2\ge 1-(1-d)^{2p}\ge\frac{2pd}{1+2pd}>3\cdot10^{-20}.
$$
These two sites alone give more than $2.25\cdot10^{-36}$. The other sites through $H=3\cdot10^{12}$ contribute nonnegatively by [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765#page=2).

For $|\gamma|>H$ write $y=|\gamma-c|/q$ and $u=|\delta|/q\le1/40$. In the range of (1), $y>1.2499$. On $[1.2499,\pi]$ use decreasing sinc and the identity
$$
 |M_c|^2=\frac{\sinh^2 u+\sin^2 y}{u^2+y^2}.
$$
Beyond it bound the modulus by $\cosh(1/40)/\pi$. This gives, for either modulation,
$$
 |M_c|\le r=0.762,\qquad
 |M_c|\le1.1 q/|\gamma|,\qquad |R_c|\le e^{1/40}.
$$
The second bound uses $\cosh(u)/y$. In each entry save eight factors for summation with the second bound, then use the first on the remaining $2p-8$. By $|w^2-1/4|^2\le2\gamma^4$ and $\sum m_w/\gamma^2<0.11$ from [Sphere §2](Sphere.md), the norm of the **entire** remaining sum is at most
$$
 100q^8 e^{n/2}r^{2p-8}<10^{-270}.
$$
Indeed $e^{1/2}r^2<1$ and one may use $p\ge n$ and the endpoint $n=20\,000$. Subtraction proves (1). The accompanying program **verify_scale.py** checks the numerical guards with rationals, using explicit Taylor upper bounds. The two brackets are proved in **verify_pair.py**. This calculation gives no new zero verification height.

## 3. A finite spectral condition at any fixed width parameter

Fix any $q\ge20$, including values outside (1). Write
$$
 L_q(w)=|M_a(w)M_b(w)|,\quad
 s_q(w)=\delta+\log L_q(w),\quad D_q=\max_w s_q(w)
$$
with score $-\infty$ for a zero multiplier. The maximum exists since the scores tend to $-\infty$ with height and at $ia$ both factors are nonzero. We will prove the following dichotomy at $t=n$.

* If $D_q\le0$, the mixed entry tends to zero, and both diagonal entries have strictly positive limits. The determinant is eventually positive.
* If $D_q>0$, the mixed entry has absolute value $\exp(D_qn+O_q(\sqrt n))$ and the determinant tends to $-\infty$.

Only sites with $|\gamma|<2q+22$ can have nonnegative score. Outside that interval both $y$ exceed or equal two, so $|M_c|\le\cosh(1/40)/2$ and $e^{1/2}L_q<1$. Thus this criterion at each fixed $q$ is a finite spectral condition. It does not assert an effective separation of an exactly zero score from a tiny positive one.

For the proof first note that $|M_c|\le1$ with equality only at $ic$. This is immediate on the line. Off the line $|\gamma|>H$ by the same height input, so $y>4u$. For $0<y\le1$, $y^2-\sin^2 y\ge y^4/4$ by Taylor's inequality, while $\sinh^2u-u^2\le u^4$. For $1\le y\le\pi$ use the same gap at one and monotonicity of $y^2-\sin^2 y$. For $y\ge\pi$ the bound $\cosh(1/40)/\pi$ suffices. Consequently $L_q<1$ at every site, and $s_q\ge0$ requires $\delta>0$.

For fixed $q$, saving eight powers as in §2 gives a summable majorant for the diagonal series. At the one site $ic$ in the diagonal for $c$ the multiplier is identically one. At every other site it tends to zero. Hence the diagonal limit is $m_{ic}(c^2+1/4)^2$. If $D_q\le0$, writing $k=p-n$ gives
$$
 e^{\delta n}L_q^p=e^{(n-4)s_q+4\delta}L_q^{k+4}.
$$
The saved four products supply the same majorant. The factor $L_q^k$ tends to zero at every site, including a possible zero score. This proves the first case.

## 4. Why one complex observation suffices

Suppose $D_q>0$. Every maximizing site is off the line and has $y<2$ for both modulations. Indeed any one factor with $y\ge2$ already gives $e^{1/2}|M_c|<1$ and the other factor is at most one. For fixed $u$, $|M_c|^2$ decreases strictly with $y$ for $0<y<\pi$. It is a weighted mean of $(\sinh u/u)^2$ and $(\sin y/y)^2$ with weights $u^2,y^2$. The second quantity decreases strictly, acquiring more weight. At $u=0$ use just the second quantity.

A negative ordinate loses strictly to its conjugate, since $|\gamma|>H>b>a>0$. Among the finitely many maximizing sites take the one with largest $L_q$. This site is unique. Equal scores and equal products would give equal $\delta$, then equal positive ordinates by the strict decrease above. Call it $w_*$. All dyadic factors at $w_*$ are nonzero and their deviations from one are summable. Thus the product of those factors is nonzero. The coefficient $m_{w_*}(w_*^2-1/4)^2 R_a(w_*)R_b(w_*)$ is nonzero as well.

The other tied sites are smaller in modulus by a factor $O_q(e^{-c_q\sqrt n})$ for some $c_q>0$, from $L_q^{p-n}$. The remaining scores are bounded above by $D_q-\eta_q$ for some $\eta_q>0$ by local finiteness and decay at infinity. The saved four products in §3 bound the sum of the remaining terms by $O_q(e^{(n-4)(D_q-\eta_q)})$. Consequently the absolute value of the mixed entry is
$$
 (1+o(1))m_{w_*}|w_*^2-1/4|^2 |R_a(w_*)R_b(w_*)|
 \,e^{nD_q} L_q(w_*)^{\lfloor\sqrt n\rfloor}.
$$
This proves the second case. For any one fixed site with $\delta>0$ the two multipliers tend to one as $q\to\infty$, so every sufficiently large $q$ has $D_q>0$. Conversely if there is no such site both vectors are tested by a positive form at every scale. This proves (2). In fact $D_q\to\Delta$, by the upper $D_q\le\Delta$ and the lower from any one fixed site before taking a supremum.

## 5. There can be only one transition

There is a single $q_*\in(2.4\cdot10^{12},\infty]$ such that the determinant is eventually positive at every fixed $20\le q\le q_*$ and tends to minus infinity at every fixed $q>q_*$. For $q_*=\infty$ the first statement refers to all finite $q$. If $q_*<\infty$, at least one actual site has score zero at $q_*$.

To see this, consider a fixed right site. As soon as both $y_c=|\gamma-c|/q$ are at most two, both moduli increase strictly with $q$. In the Euler product for $\sinh z/z$ use $z=(w-ic)/q$ and $u=\delta/q$. Each squared factor modulus is
$$
 \left|1+\frac{z^2}{\pi^2 k^2}\right|^2
 =1-\frac{2(y_c^2-u^2)}{\pi^2 k^2}
   +\frac{(y_c^2+u^2)^2}{\pi^4 k^4}.
$$
It increases strictly with $q$ because
$(y_c^2+u^2)^2<\pi^2 k^2(y_c^2-u^2)$
by $u<y_c/4$ and $y_c\le2$. The positive infinite product has the same strict inequality by retaining the first factor. Before both arguments reach this range the score is negative by §4. Afterwards it tends to $\delta>0$. Thus every right site has exactly one crossing. A bounded interval of $q$ sees only finitely many crossings by the height cutoff in §3. Hence, if there are any, they have a least element $q_*$. At the endpoint of (1) every right site has strictly negative score by $e^{1/2}r^2<1$. This proves the claimed strict lower bound on $q_*$.

This also gives the independent obstruction in a precise form. A proof that the passing range has no finite right endpoint would suffice. Continuity alone allows a first zero score and does not provide that proof.

## 6. The reversed quantifiers are provable independently

Fix **any** integer $n\ge20\,000$ first and let $q\to\infty$, always at $t=n$. The matrix becomes strictly positive for all sufficiently large $q$, with no arithmetic construction. Here is why.

At this fixed $p$, let $h$ denote the unmodulated density at unit scale, so $f(u)=qh(qu)$. It is smooth, compactly supported, real, even and has integral one. Write $H_1(z)=\int e^{-zu}h(u)du$. In the diagonal for $c$, $T_c(w)=H_1((w-ic)/q)$. For every fixed $A>0$, repeated integration by parts on the fixed support bounds $H_1$ and its first derivative by $O_{n,A}((1+|\Im z|)^{-A})$ in $|\Re z|\le1$. In each summand replace $w$ by $i\gamma$ throughout, leaving the same ordinates and multiplicities. The absolute error per multiplicity is
$$
 O_{n,A}\big((1+|\gamma|)^3(1+|\gamma|/q)^{-A}
 +q^{-1}(1+|\gamma|)^4(1+|\gamma|/q)^{-A}\big).
$$
Choose $A>5$. Summing by the Riemann–von Mangoldt count costs $O_n(q^4\log q)$. The replaced terms are nonnegative. By $H_1(0)=1$ there is a small fixed $v>0$ with $|H_1(iy)|\ge1/2$ for $|y|\le3v$. The ordinates between $vq$ and $2vq$ alone contribute $\gg_n q^5\log q$, again by that count. Both diagonals therefore have this lower bound.

In contrast the mixed entry is $O_n(q^5)$. Indeed let $K=g_a*g_b$, supported on $[-2(p+1)/q,2(p+1)/q]$. Its bilateral transform at $w$ equals that in (3) without the exponential, using the sign $e^{-wu}$. Thus the mixed sum at $t=n$ is the convolution $K*B''$ there, with $B$ as in [Sphere](Sphere.md). By the distribution formula in [Shell §2](Shell.md), on a fixed neighborhood of $n>0$ the distribution $B''$ is a finite signed measure on compact subsets. Since each $g_c$ has sup norm $O_n(q^3)$ and support length $O_n(1/q)$, $\|K\|_\infty=O_n(q^5)$. This proves the claimed upper, even at a prime-power atom. It is smaller than the two diagonal lower bounds by a factor tending to zero. Strict positivity follows.

In particular, one can independently construct passing pairs with **both parameters tending to infinity**, by selecting $q$ large enough after each $n$. That conclusion by itself cannot be used in the proof of (2). In (2) one must hold the same $q$ fixed through arbitrarily late $n$. The finite band in (1) does this, but extending it to arbitrarily large fixed $q$ is the unsolved independent upper. The [arithmetic route](Comparison.md) supplies the conclusion through its retained inputs.
