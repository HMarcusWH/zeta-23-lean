# What a positive divisor convolution can actually prove

**The outcome differs for the two kernels.** I tried to control the constant Weil entry by replacing its Mangoldt kernel with nonnegative divisor weights and using $\Lambda*1=\log$. If the replacement must cover even the remaining unsieved semiprimes, its exact optimal cost has a calculable excess. This excess rules out a cofinal proof in the model below, including a version allowing signed weights. The Encabulator ramp itself admits a positive replacement with zero excess. Its cost still contains the original prime deficit.

## 1. The proposed bound and its exact optimum

For $x\ge2$ let $f$ be nonnegative and nondecreasing, zero below one. Write
$$
 f_n=f(x/n),\qquad S_f(x)=\sum_{n\le x}\Lambda(n) f_n.
$$
For the constant Weil entry take $f(y)=\sqrt y[\log y]_+$. Then $S_f(x)=\sqrt{x}P(\log x)$ in the notation of Quarter, and the proposed arithmetic upper is $S_f(x)\le4x$. For the unweighted ramp take $f(y)=[y-1]_+$, giving the prime term of $G(x)$.

Let $x^{1/3}\le z\le\sqrt x$. Require a cover at every prime power and at all integers $n\in[2,x]$ with no prime divisor $\le z$. The extra rows are precisely products $pq\le x$ of distinct primes above $z$. In fact one may keep any subset $E$ of these unordered pairs. If $z$ is smaller, keeping just this subset still provides a lower bound. Let the cover be
$$
 C_n=\sum_{m\le x,\ n\mid m} A_m\ge f_n\qquad(n\text{ a required row}),\qquad
 \sum_{m\le x}[-A_m]_+\log m\le K,\qquad K\ge0 .
$$
All $A_m$ may depend on $x$. Divisor summation gives $\sum_m A_m\log m=\sum_n\Lambda(n)C_n\ge S_f(x)$. The restriction to extra rows models a pointwise kernel majorant after eliminating small factors. It is an assumption on this proof method, not a condition imposed by the Weil form.

Put $T_p=\sum_{\{p,q\}\in E} f_{pq}$ and
$$
 L_f(x,E)=\sum_{p>z}(\log p)\,[f_{p^2}+T_p-f_p]_+ .
$$
Then the **exact minimum** of $\sum A_m\log m$ is
$$
 \boxed{ S_f(x)+[L_f(x,E)-K]_+. } \tag{1}
$$
This includes all nonnegative weights by taking $K=0$ and ignoring the irrelevant $A_1$.

**Proof.** First take nonnegative weights. For each $p>z$, the multiples of $p^2$ and the multiples of the individual $pq$ in its row are disjoint up to $x$. Any overlap needs three factors above $z$. Thus $C_p\ge\max(f_p,f_{p^2}+T_p)$. The remaining prime powers also contribute at least their required amounts. This is the lower bound. To attain it, start with all other weights zero and use
$$
 A_{pq}=f_{pq}\quad(\{p,q\}\in E),\qquad
 A_{p^j}=f_{p^j}-f_{p^{j+1}}\quad(j\ge2),\qquad
 A_p=[f_p-f_{p^2}-T_p]_+ .
$$
The prime-power tails telescope. For signed weights their positive parts remain a cover and increase the objective by at most $K$. This proves the claimed lower bound jointly with $\sum A_m\log m\ge S_f(x)$. To attain it, subtract $\min(1,K/L_f)[f_{p^2}+T_p-f_p]_+$ at each overloaded $p$ when $L_f>0$. These changes affect no higher rows. This proves (1).

## 2. Fixed sieve exponents leave a main term

For the rest of §§2–4 use the Weil kernel and all extra rows. If $z=x^\alpha$ with fixed $1/3\le\alpha<1/2$, then
$$
 S_f(x)\sim 4x,\qquad
 \boxed{ L_f(x,E)=4x\log((1-\alpha)/\alpha)+o_\alpha(x). } \tag{2}
$$
Consequently the best positive replacement overshoots $4x$ at every sufficiently large $x$, even with a negative budget $K=o(x)$.

Here are the estimates. The prime number theorem and partial summation give
$$
 \sum_{p\le y}(\log p) f(y/p)\sim y\int_0^1 u^{-1/2}\log(1/u)\,du=4y.
$$
For the small-$u$ tail use $\sum_{p\le V}\log p\ll V$ in dyadic bands. Using $\sum_{n\le V}\Lambda(n)\sim V$ gives the same formula with prime powers. The difference between $\sum_p(\log p)T_p$ and $L_f$ is at most $\sum_{p\le x/z}f_p\log p\ll (x/\sqrt z)(1+\log z)$, by the same bands. Temporarily include the diagonal $p=q$, at cost $O(\sqrt x\log^2 x)$. Summing first over all $p\le x/q$ for each $z<q\le x/z$ gives
$$
 (4+o(1))x\sum_{z<q\le x/z}\frac1q
 =(4+o(1))x\log((1-\alpha)/\alpha),
$$
since $x/q\ge z$ and the reciprocal-prime formula on this range follows by partial summation. The terms with $p\le z$ that must be removed cost at most
$$
 \ll \sum_{z<q\le x/z}\sqrt{xz/q}\,(1+\log(x/(zq)))\ll_\alpha x/\log x .
$$
For the last inequality group $q$ downwards dyadically from $x/z$ and use the prime count bound with $\log q\ge\alpha\log x$. This proves (2). For any subset $E$ the cost $L_f$ differs from its retained pair mass $\sum_{\{p,q\}\in E}f_{pq}\log(pq)$ by at most the same $O((x/\sqrt z)(1+\log z))$. Thus reducing the loss to $o(x)$ at a fixed exponent with $K=o(x)$ requires removing all but $o(x)$ of that weighted pair mass.

## 3. The transition close to the square root

Write $Y=\sqrt x$, $L=\log x$, $\lambda=x^{-1/8}L$, and fix $c>0$. Set $z=Y e^{-c\lambda}$. Then
$$
 \boxed{\quad
 L_f(x,E)=x^{5/8} L^2\left(\int_0^{2c}[v^2-1/2]_+\,dv+o_c(1)\right).\quad} \tag{3}
$$
For $c<1/(2\sqrt2)$ the loss actually vanishes for all sufficiently large $x$. For $c>1/(2\sqrt2)$ the integral is $8c^3/3-c+1/(3\sqrt2)>0$. At equality (3) gives only a little-oh bound. In the original coordinates the transition occurs at a distance asymptotic to $x^{3/8}\log x/(2\sqrt2)$ below $\sqrt x$.

The external input here is the short-interval prime number theorem for lengths $\ge Y^{7/12+\epsilon}$, as stated by [Matomäki and Teräväinen, equation (1.1)](https://www.utupub.fi/bitstream/handle/10024/183097/4411198-10.4171-jems-1205-print.pdf?isAllowed=y&sequence=1#page=1). Use it only at lengths comparable to $Y\lambda=Y^{3/4}L$. Write $s_p=\log(Y/p)/\lambda$ and restrict to $-c\le s_p<c$. For every fixed subinterval $I$ in this range,
$$
 \sum_{s_p\in I}\log p=(|I|+o(1))\,Y\lambda,\qquad
 \#\{p:s_p\in I\}=(2|I|+o(1))\,Y\lambda/L.
$$
Indeed the actual interval has length $(|I|+o(1))Y\lambda$, higher powers cost $O(\sqrt Y\log^2 Y)$, and $\log p\sim L/2$. This gives convergence against continuous test functions by step approximation, uniformly for the family $v\mapsto[s+v]_+$, $|s|\le c$, using its common Lipschitz bound.

Only the displayed range of $p$ can contribute to the loss. Uniformly there,
$$
 \begin{aligned}
 f_p&=x^{1/4}L(1/2+o(1)),\qquad f_{p^2}=O_c(\lambda),\\
 f_{pq}&=\lambda [s_p+s_q]_++O_c(\lambda^2),\\
 T_p&=\frac{2Y\lambda^2}{L}
 \left(\int_{-c}^c [s_p+v]_+\,dv+o(1)\right)
 =x^{1/4}L\big((s_p+c)^2+o(1)\big).
 \end{aligned}
$$
Omitting the diagonal affects the row sum by $O_c(\lambda)$. Taking the positive part is Lipschitz. Integrating the row differences against the first prime measure gives (3). Strictly below the transition the whole row difference is uniformly negative, proving the stronger vanishing claim.

## 4. Consequence for the cofinal fourth-power test

Take $x=m^4$ and $c>1/(2\sqrt2)$. Even allowing $K=o(x^{5/8}\log^2 x)$, no such covers can have a subpower cofinal positive energy for their normalized excess above $4\sqrt{x}$. More explicitly, replace $P(4\log m)$ in the positive-part energy of Quarter by $\sum A_k\log k/\sqrt x$. That energy cannot satisfy the proposed upper for every tolerance on arbitrarily late blocks.

Indeed if it did, domination of the actual $P$ would give RH by the cofinal fourth-power implication of Quarter. Under RH the zero series for $B(t)$ is bounded by $2\sum_\gamma m_\gamma/\gamma^2<\infty$ and the explicit formula gives
$$
 P(\log x)=4\sqrt x+O(1+\log x).
$$
But (1) and (3), after division by $\sqrt x$, force a positive excess $\gg_c x^{1/8}\log^2 x$ eventually. Its square with weight $1/m$ sums to $\gg_c N^{3/2}\log^4 N$ on $N\le m\le\lceil N^{3/2}\rceil$, a contradiction. This argument uses the implication proved in Quarter and makes no assumption that RH holds. It also excludes a uniformly bounded absolute correction to the normalized replacement. Signed constructions paying the full cost in (1), or arguments that treat the rough composite rows differently, are outside this obstruction.

## 5. The unweighted ramp behaves differently

Take $f(y)=[y-1]_+$. An exact positive cover is available even with **all** integer rows. For each prime $p$ write $s_j=\lfloor x/p^j\rfloor-[x/p^j-1]_+$ for $j\ge1$. Then $0\le s_j\le1$ and the sequence vanishes eventually. Start with $A_m=1$ for every $m\le x$ and replace
$$
 A_{p^j}=1-s_j+s_{j+1}.
$$
These weights are nonnegative. Every multiple of an integer with two distinct prime factors is unchanged, so its coverage is $\lfloor x/n\rfloor\ge f_n$. For a prime-power row the changes telescope to give $\lfloor x/p^j\rfloor-s_j=f_{p^j}$. Hence the replacement has the exact minimum possible objective $S_f(x)$.

The remaining evaluation is
$$
 S_f(x)=\log(\lfloor x\rfloor !)
 -\sum_{p^j\le x}(\log p)\,(1-\{x/p^j\}).
$$
This follows by summing $j(-s_j+s_{j+1})$ in each prime tower. At an integer argument it recovers precisely the deficit identity behind the earlier bridge. The positive cover supplies no estimate of the last fractional-part sum. In particular the barrier for the Weil kernel is specific to its shape. The proof leaves the independent upper for both profiles open.
