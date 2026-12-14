# Exact integer dilations and the origin of a finite sieve

The sign of the limiting logarithmic determinant can be tested against a **known unit mean**. The result below gives a periodic array, with an integer version in §6, whose shift average tends to one over every sufficiently long interval. At the specific origin its energy tends either to zero or to infinity. The second alternative, if it occurs, persists throughout a growing initial segment. The proof does not exclude it.

## 1. Statement

Let $Q\ge 8$ be an integer, $L=\log Q$, $J=\lfloor Q/4\rfloor$. Use the Möbius function $\mu$, the von Mangoldt function $\Lambda$, and $\psi(x)=\sum_{n\le x}\Lambda(n)$. On the integers put
$$
 B_Q(n)=\sum_{\substack{d\le Q\\d\mid n}}\mu(d)\frac{\log(Q/d)}L,\qquad
 P_Q=\prod_{p\le Q}p .
$$
Here $p$ runs over primes and every positive integer divides zero. For integer shifts $a$ define
$$
 T_j(a)=\sum_{a+2j<n\le a+3j} B_Q(n)
         -\sum_{a+j<n\le a+2j} B_Q(n),\qquad
 E_Q(a)=\sum_{j=1}^J \frac{|T_j(a)|^2}{j^2}.
$$
Both functions are periodic modulo $P_Q$. This uses the exact fractional part, since
$$
 T_j(a)=-\sum_{d\le Q}\mu(d)\frac{\log(Q/d)}L
 \left(\left\{\frac{a+3j}d\right\}
 -2\left\{\frac{a+2j}d\right\}+\left\{\frac{a+j}d\right\}\right).
$$
Indeed, the three linear parts cancel. The integer jumps give the identity $LB_Q(n)=\Lambda(n)$ for every $2\le n\le Q$, by Möbius inversion. Thus, whenever $0\le a\le Q/4$,
$$
 LT_j(a)=\psi(a+3j)-2\psi(a+2j)+\psi(a+j). \tag{1}
$$
In particular there is no contribution of the exceptional $n=1$.

Let $\rho$ denote a distinct nontrivial zeta zero with multiplicity $m_\rho$, put
$$
 \delta_*=\sup_\rho(\Re\rho-1/2),\qquad
 \omega(s)=3^s-2\cdot2^s+1 .
$$
Use $D$ from [Prediction §1](https://github.com/HMarcusWH/zeta-23-lean/blob/7f18f7cb4066a1837740f3c6b7491fbd575ca9a0/research/step4-local-20261212/local/proofs/Prediction.md#L7-L57). By reflection $D=0$ exactly when $\delta_*=0$.

**Shift mean.** Uniformly in the integer starting point $b$, as $Q\to\infty$ and $H/Q^2\to\infty$,
$$
 \frac1H\sum_{a=b}^{b+H-1} E_Q(a)\ \longrightarrow\ 1 . \tag{2}
$$

**Origin.** The two possibilities are
$$
 \begin{aligned}
 D=0&\ \Longrightarrow\quad
     (\log Q)E_Q(0)\longrightarrow
     \sum_\rho\frac{m_\rho^2|\omega(\rho)|^2}{|\rho|^2}\ \in (0,\infty),\\
 D>0&\ \Longrightarrow\ E_Q(0)=Q^{2\delta_*+o(1)} .
 \end{aligned} \tag{3}
$$
In the second case, for every fixed $0<\eta<1$,
$$
 \min_{0\le a\le Q^{1-\eta}} E_Q(a)=Q^{2\delta_*+o(1)}. \tag{4}
$$
Here and below the shifts are integers. The supremum over zeros need not be attained.

Consequently $D=0$ is equivalent to the value at zero being at most the average on $0\le a<Q^3$ for arbitrarily large $Q$. It is also equivalent to $E_Q(0)\le 1$ for arbitrarily large $Q$. Formula (2) proves many bounded values but does not place one in the initial interval of (4). In terms of the normalized ordinary Gram determinants from Prediction, the question is whether $\log\Delta_M-2M\log F(0)$ has sublinear growth. Its limit after division by $M$ is $2D$. The array above contains no unknown logarithmic mean.

## 2. A finite Fourier computation

Write $e(x)=e^{2\pi i x}$. For a reduced frequency $h/q$, $1\le h<q\le Q$, the Fourier coefficient of $B_Q$ is
$$
 c_q=\sum_{\substack{d\le Q\\q\mid d}}\frac{\mu(d)}{dL}\log(Q/d).
$$
This follows by expanding $\mathbf1_{d\mid n}$. The constant coefficient disappears in $T_j$. For $x=h/q$ the squared multiplier of the two consecutive blocks is $4\sin^4(\pi jx)/\sin^2(\pi x)$. Thus the exact period mean equals
$$
 V_Q=\sum_{2\le q\le Q}|c_q|^2
       \sum_{\substack{1\le h<q\\(h,q)=1}}
       \sum_{j\le J}\frac{4\sin^4(\pi j h/q)}{j^2\sin^2(\pi h/q)}. \tag{5}
$$
One may sum over all denominators since nonsquarefree ones have $c_q=0$.

We justify the replacement of the full period by a short interval. For any coefficients $b_x$ on these frequencies, the sum of $|\sum b_x e(ax)|^2$ over $H\ge Q^2$ consecutive integers is
$$
 \big(H+O(Q^2)\big)\sum_x|b_x|^2.
$$
Indeed let $U=Q^2$. Majorize the indicator of $[b,b+H-1]$ by the average of indicators of $[b-U+1+t,b+H-1+t]$ for $0\le t<U$. Minorize by the corresponding average on $[b+t,b+H-U+t]$. Each diagonal is $H\pm(U-1)$. Two geometric sums bound each off-diagonal entry in absolute value by $1/(4U\|x-y\|_{\mathbb R/\mathbb Z}^2)$. The spacing is at least $1/Q^2$, so the absolute row sums off the diagonal are $O(Q^4/U)$. Use $2|b_x b_y|\le |b_x|^2+|b_y|^2$. Apply this result for each $j$ and add. It suffices to show $V_Q\to1$.

For $0<x\le 1/2$ one has
$$
 \sum_{j\ge1}\frac{4\sin^4(\pi jx)}{j^2}=\pi^2 x
$$
by $4\sin^4 v=4\sin^2v-\sin^2(2v)$ and the Fourier series of $x(1-x)$ on $[0,1]$. Thus the two inner sums in (5) equal
$$
 2\varphi(q)\log q\,(1+o_{q\to\infty}(1))+O(q^2/Q). \tag{6}
$$
For the truncation use $\sum_{h<q}\csc^2(\pi h/q)\ll q^2$. For the main term use symmetry and $\pi^2 x/\sin^2(\pi x)=1/x+O(1)$. For $q>2$, inclusion-exclusion and the harmonic sum give
$$
 \sum_{\substack{h\le q/2\\(h,q)=1}}\frac1h
 =\frac{\varphi(q)}q\left(\log(q/2)+\gamma_E+
      \sum_{p\mid q}\frac{\log p}{p-1}\right)+O(2^{\nu(q)}/q),
$$
where $\nu(q)$ counts distinct prime divisors. The harmonic approximation with error $O(1/x)$ is valid also for $1/2\le x<1$. The sum $R(q)=\sum_{p\mid q}\log p/(p-1)$ is $o(\log q)$ by splitting at $\sqrt{\log q}$ and bounding the small terms by the sum over all integers. Also $2^{\nu(q)}\ll\varphi(q)$ by the Euler factors. This proves (6), with the bounded denominator $2$ treated separately.

For the coefficients we need
$$
 |c_q|\ll \frac{|\mu(q)|}{\varphi(q)L},\qquad
 c_q=\frac{\mu(q)}{\varphi(q)L}(1+o(1))
 \quad (q\le Q^{1-\epsilon}) \tag{7}
$$
uniformly for each fixed $\epsilon>0$. Put
$$
 R_0(x)=\sum_{n\le x}\frac{\mu(n)}n\log(x/n).
$$
The classical prime number theorem with remainder, in the form of [Murty and Saha, Proposition 2](https://arxiv.org/pdf/1506.01945#page=4), gives $R_0(x)=1+o(1)$ by partial summation. More explicitly $\sum\mu(n)/n=0$, $\sum\mu(n)\log n/n=-1$ by taking the value and derivative at $1$ of $1/\zeta(s)$ from the right. The estimate $\sum_{n\le x}\mu(n)\ll x e^{-c\sqrt{\log x}}$ controls the tails even with the extra logarithm. Thus $R_0$ is bounded for $x\ge1$.

For squarefree $q$ the restriction $(n,q)=1$ can be imposed by convolving the Möbius function with the indicator of integers supported on primes dividing $q$. This gives
$$
 c_q=\frac{\mu(q)}{qL}
   \sum_{\substack{t\le Q/q\\p\mid t\ \Rightarrow\ p\mid q}}
       \frac1t R_0(Q/(qt)).
$$
The unrestricted sum of the weights $1/t$ on this support is $q/\varphi(q)$. When normalized to a probability, the expectation of $\log t$ is $R(q)$. Uniformly for $q\le Q^{1-\epsilon}$ the normalized mass above $(Q/q)^{1/2}$ is $o(1)$ by Markov's inequality. On the other part $R_0$ tends uniformly to one. This proves (7).

Finally
$$
 \sum_{q\le X}\frac{\mu(q)^2\log q}{\varphi(q)}
 =\tfrac12\log^2 X+O(\log(2X)),\qquad
 \sum_{q\le X}(q/\varphi(q))^2\ll X .
$$
For the first identity convolve $n\mapsto1/n$ with the multiplicative sequence having values $h(p)=1/(p(p-1))$, $h(p^2)=-h(p)$, zero at higher powers. Its total sum is one and $\sum |h(n)|n^{1/4}<\infty$, so summing the convolution proves the identity by the elementary harmonic sums. For the second expand the product over $p\mid q$ of $1+O(1/p)$ with positive increments and sum over multiples. Inserting (6)–(7) into (5), the truncation costs $O(L^{-2})$. The range $q\le Q^{1-\epsilon}$ contributes $(1-\epsilon)^2+o(1)$ and the rest costs $O(\epsilon)+o(1)$. Let $\epsilon\downarrow0$ to conclude (2).

## 3. The Mellin expansion at the origin

We give details allowing possible multiple zeros and no gap at the rightmost real part. Define
$$
 A(x)=\psi(3x)-2\psi(2x)+\psi(x),\qquad
 b_\rho=-m_\rho\,\omega(\rho)/\rho .
$$
No coefficient vanishes. Indeed for $0<\sigma<1$, strict concavity gives $3^\sigma+1<2\cdot 2^\sigma$, so $3^s+1$ cannot equal $2\cdot2^s$ at $\Re s=\sigma$. We will use the expansion on $u>0$
$$
 e^{-u/2}A(e^u)=P(u)+R(u),\qquad
 P(u)=\sum_\rho b_\rho e^{(\rho-1/2)u},\qquad R\in L^2(0,\infty). \tag{8}
$$
The series converges locally in $L^2$ on the whole real axis, with
$$
 \int_v^{v+1}|P|^2\,du\ll e^{2\delta_*|v|}.
 \tag{9}
$$
The same estimates and expansion hold for $e^{-u/2}(\psi(e^u)-e^u)$ with coefficients $-m_\rho/\rho$.

Here is a justification. The count of ordinates with multiplicities in a unit interval at height $t$ is $O(\log(2+|t|))$ by [Riemann–von Mangoldt, as stated in Maples and Rodgers, Theorem 1.1](https://arxiv.org/pdf/1404.3080#page=1). In particular
$$
 \sum_{n\in\mathbb Z}
 \left(\sum_{n\le\Im\rho<n+1}m_\rho/|\rho|\right)^2<\infty .
$$
For a finite subsum integrate the square against $e\,e^{-(u-v)^2}$ on the whole real axis, which majorizes the interval indicator. Each cross term is bounded by an absolute constant times the product of the absolute coefficients times $e^{2\delta_*|v|}e^{-(\Im\rho-\Im\rho')^2/4}$, by the Gaussian integral and reflection. Group by unit intervals and sum using the summable Gaussian in their difference. This proves (9) and the tail bound with the corresponding tail of the coefficient sum of squares.

For completeness, write $Z(s)=-\zeta'(s)/\zeta(s)$. For $u>0$ the inverse Laplace integral of $Z(s)e^{su}/s^2$ on $\Re s=2$, with measure $ds/(2\pi i)$, equals $\sum_{n\le e^u}\Lambda(n)(u-\log n)$ by absolute convergence. Move to $\Re s=-1$. The pole at $1$ contributes $e^u$, the nontrivial zeros contribute $-\sum m_\rho e^{\rho u}/\rho^2$, and the pole at $0$ of the integrand contributes a polynomial of degree at most one. For the shift choose heights $T$ in successive unit bands tending to infinity with distance $\gg1/\log T$ from all ordinates, possible by the unit count. On the horizontal sides $Z(s)\ll\log^2 T$. Indeed subtract the logarithmic derivative of completed xi at $2\pm iT$ from that at $s$ on the same side. The Hadamard expansion gives differences of simple fractions. The nearby terms within five height units cost $O(\log^2 T)$ by the chosen separation and the rest have an inverse-square majorant in height distance. The gamma and rational terms cost $O(\log T)$ by Stirling's formula and the reference zeta term is bounded by the Euler product. The same calculation gives $Z(-1+it)\ll\log(2+|t|)$ without height exclusions because every nontrivial zero is horizontally separated.

Differentiate the shifted identity in distributions on $u>0$. The zero series after differentiation agrees with its locally square-integrable sum just proved. The derivative of the left-line integral is $e^{-u}$ times the inverse Fourier transform of $Z(-1+it)/(-1+it)$, an $L^2$ function by Plancherel. After multiplication by $e^{-u/2}$ the constant term also belongs to $L^2(0,\infty)$. This proves the asserted expansion for $\psi(e^u)-e^u$. Combining its three translates gives (8).

For each fixed integer $a\ge0$ put
$$
 A_a(x)=\psi(a+3x)-2\psi(a+2x)+\psi(a+x).
$$
For $x\in[j,j+1)$, $j\ge1$,
$$
 |A_a(x)-A_a(j)|\ll\log(2+a+j)
$$
by counting the finitely many possible jumps. In particular at $a=0$ the difference between the two square roots
$$
 \left(\sum_{j\le J}|A(j)|^2/j^2\right)^{1/2},\qquad
 \left(\int_1^{J+1}|A(x)|^2\,\frac{dx}{x^2}\right)^{1/2}
$$
is $O(1)$. Indeed compare $A(j)/j$ to $A(x)/x$ on each unit interval, using also $|A(j)|\ll j\log(2j)$. The pointwise difference is $O(\log(2j)/j)$.

If $D=0$, all exponents in (8) are imaginary. For every finite subsum the time average of its squared modulus tends to the sum of the squared coefficients. The tail version of (9) now controls the error in the square root of the average uniformly for lengths at least one. The $L^2$ remainder has vanishing mean square. Thus
$$
 \lim_{V\to\infty}\frac1V\int_0^V |e^{-u/2}A(e^u)|^2du=\sum_\rho|b_\rho|^2 .
$$
Taking $V=\log(J+1)$ gives the first line of (3) by (1). For $D>0$, summing (9) instead gives the upper $E_Q(0)\ll Q^{2\delta_*}/L^2$.

## 4. A lower bound in every sufficiently large array

Suppose $\delta_*>0$. We prove (4), which supplies the lower bound in (3) as well. Choose $0<\epsilon<\delta_*/2$ and $0<\eta<1$. Set
$$
 b=1-\theta,\qquad 0<\theta<\min(\eta/4,\epsilon/4).
$$
Use a smooth cutoff $\chi$ on the real line, equal to one for $|y-b|\le\theta/4$ and zero for $|y-b|\ge\theta/2$, between zero and one. For a fixed sufficiently small $c>0$ and a fixed real $\tau$ to be selected, let
$$
 K_L(u)=\frac{\exp(-(u-bL)^2/(2cL)-i\tau u)}{\sqrt{2\pi cL}},
 \qquad W_L(u)=K_L(u)\chi(u/L).
$$
For the exact Gaussian, (8)–(9) give
$$
 \int_{\mathbb R} K_L(u)P(u)\,du
 =\sum_\rho b_\rho \exp\big(L(b z_\rho+c z_\rho^2/2)\big),
 \qquad z_\rho=\rho-1/2-i\tau . \tag{10}
$$
The interchange follows by the tail estimate on unit intervals, since the Gaussian dominates the exponential in (9). The right side also converges absolutely for any fixed $L>0$.

Choose $c$ small enough that replacing $K_L$ by $W_L$ on the left costs $O(e^{-L})$. To see this, on $|u-bL|\ge\theta L/4$ absorb the growth factor $e^{|u|/2}$ from (9) into half the Gaussian, using $|u|\le L+|u-bL|$. Taking $c<\theta^2/1000$ suffices for large $L$, and summing the remaining Gaussian bounds on unit intervals costs only a polynomial factor.

Choose a zero with $\Re\rho-1/2>\delta_*-\epsilon/4$. For $\tau$ sufficiently close to its ordinate the corresponding real exponent $\Re(b z_\rho+c z_\rho^2/2)$ exceeds $\delta_*-\epsilon$. Choose $\tau$ there avoiding ties of real exponents for distinct zeros. For different ordinates the difference is a nonconstant affine function of $\tau$. For equal ordinates the exponents are strictly increasing with the real part, since $b>c/2$. Only finitely many exponents exceed any fixed threshold because of the negative quadratic in the ordinate. Thus a unique maximum $\lambda>\delta_*-\epsilon$ is attained and is separated from all the others by a positive gap. The leading coefficient is nonzero. Absolute convergence at $L=1$ bounds the remaining sum by $O(e^{(\lambda-\kappa)L})$ for some $\kappa>0$. The remainder $R$ in (8) contributes $O(1)$ by Cauchy–Schwarz. This proves
$$
 \left|\int W_L(u)e^{-u/2}A(e^u)\,du\right|\gg e^{\lambda L}. \tag{11}
$$

To see why a large shift range shares this lower bound, replace $\epsilon$ above, if needed, by a smaller positive number so $\epsilon<\eta/8$. Write $R_1(y)=\psi(y)-y$. The linear terms cancel also for $A_a$. In the integral of each $R_1(a+l e^u)$, $l=1,2,3$, use $v=\log(e^u+a/l)$. The transformed integrand is
$$
 e^{-v/2}R_1(l e^v)
 \big(1-(a/l)e^{-v}\big)^{-3/2}
 W_L\!\left(v+\log(1-(a/l)e^{-v})\right) .
$$
For $0\le a\le Q^{1-\eta}$, the original and shifted supports together lie in
$$
 (1-3\theta/2)L-1\le v\le(1-\theta/2)L+1.
$$
On this interval $(a/l)e^{-v}\ll e^{-\eta L/2}$. Both $W_L$ and its first derivative are bounded independently of $L$, so the multiplier of $e^{-v/2}R_1(l e^v)$ differs from $W_L(v)$ by $O(e^{-\eta L/2})$. The integral of the absolute value of this last prime error with the factor $e^{-v/2}$ is $O((1+L)e^{\delta_* L})$ on the indicated interval by (9) and the single-$\psi$ expansion. Thus (11) remains true with $A_a$ uniformly in those shifts.

The support in (11) lies in $1\le e^u\le J$ for large $Q$. Also $\|W_L\|_2=O(1)$. By Cauchy–Schwarz,
$$
 e^{\lambda L}\ll \left(\int_1^J |A_a(x)|^2\,\frac{dx}{x^2}\right)^{1/2}
 \ll L\,E_Q(a)^{1/2}+O(L).
$$
The last comparison uses (1) and the jump bound above, now replacing just $A_a(x)$ by $A_a(j)$ inside the weighted integral. Since $\epsilon$ may be taken arbitrarily small, this proves (4) together with the upper at $a=0$.

## 5. What iterated integer dilation transmits

For $x>0$ define $A_x^\circ(n)=\sum_{d\mid n,\ d\le x}\mu(d)\log(x/d)$, so $A_Q^\circ=LB_Q$. For positive integers $r,n$ the exact identity is
$$
 A_Q^\circ(rn)=
 \sum_{\substack{d\mid\operatorname{rad}(r)\\(d,n)=1}}
 \mu(d) A_{Q/d}^\circ(n). \tag{12}
$$
Indeed, split a squarefree divisor of $rn$ into the primes dividing $n$ and the remaining primes. For a single prime $p$ this gives $A_Q^\circ(pn)=A_Q^\circ(n)-\mathbf1_{p\nmid n} A_{Q/p}^\circ(n)$. Iteration therefore retains the changing cutoff and coprimality restrictions.

Define a dilated block by replacing $B_Q(a+i)$ by $B_Q(a+ri)$ in the two sums over $2j<i\le3j$ and $j<i\le2j$, and call its energy $E_{Q,r}(a)$ with the original upper index $J$. Two concrete consequences delimit the propagation available from (12).

* For $(r,P_Q)=1$, one has $E_{Q,r}(a)=E_Q(r^{-1}a\bmod P_Q)$ exactly. Every divisibility test by a squarefree $d\le Q$ is unchanged after multiplication by the unit $r^{-1}$. The exceptional origin is fixed by all these permutations. The mean over the unit orbit of $1$ is at most $O(\log Q)$, since the total period mean is bounded and $P_Q/\varphi(P_Q)\ll\log Q$. Thus in the positive-displacement case the large value at $1$ from (4) cannot persist throughout that orbit.
* On multiples of $r>1$ the initial prime range has a different behavior. In $E_{Q,r}(0)$ restrict the sum to $j\le Q/(3r)$. Every term is zero if $r$ has two distinct prime factors. If $r$ is a power of a prime $p$, the whole restricted sum is $O((\log p/L)^2)$, since only $i$ equal to powers of $p$ can contribute to the two blocks and $(j,3j]$ contains at most two of them. These conclusions follow from $LB_Q(ri)=\Lambda(ri)$ throughout this restricted range. Large values of the undilated prime statistic, if present, cancel on these multiples.

For the product bound in the first item, expansion of $P_Q/\varphi(P_Q)$ sums $1/n$ over integers with all prime factors at most $Q$. Alternatively compare its logarithm with $\log\zeta(1+1/L)$. The difference is bounded above by $O(1)+L^{-1}\sum_{p\le Q}(\log p)/p=O(1)$ by the elementary Chebyshev bound and partial summation, and $\zeta(1+1/L)\le 1+L$.

There is a quantitative restriction on how much of a longer ordinary interval can share the exceptional size. The upper half of the estimate in §2, by extending any interval shorter than $Q^2$, gives for any $U>0$ and any $H\ge1$
$$
 \#\{b\le a<b+H:E_Q(a)\ge U\}\ll (H+Q^2)/U .
$$
For $U=Q^{2\delta_*-o(1)}$ this still allows an entire initial interval of the length in (4), even if $\delta_*=1/2$. Thus the computed mean and these dilation formulas have not yielded the required sign at zero.

## 6. An integer comparison with the same alternatives

If exact finite comparison is desired, replace $\log(Q/d)/L$ by $k_d/Q^2$, where $k_d$ is the greatest integer $0\le k\le Q^2$ such that
$$
 d^{Q^2}Q^k\le Q^{Q^2}.
$$
Each coefficient changes by at most $Q^{-2}$, so each value of $B_Q$ changes by at most $1/Q$. Each $T_j$ changes by at most $2j/Q$, and the square root of the energy changes uniformly by $O(Q^{-1/2})$. The same norm estimate over any interval of shifts bounds the change in the square root of the mean. Consequently (2)–(4) hold for the rounded energies with unchanged asymptotics. Clearing denominators, the comparison of the rounded origin with the rounded average on $0\le a<Q^3$ uses only integers. The outstanding step is still to prove this comparison at arbitrarily large sizes.

## 7. A limitation of the dilation recurrence

The recurrence (12), the shift mean (2), and even exact agreement at prime powers are insufficient on their own. In this section only, perturb the weight $\log x$ for $x\ge1$ to $\log x+g(x)$, using this same function at every cutoff. The coefficients in $B_Q$ become $\mu(d)(\log(Q/d)+g(Q/d))/L$. Keep the normalization $L=\log Q$. Write $\widetilde E_Q$ for the modified energy. Formula (12) continues to hold as an identity for the modified unnormalized arrays, by the same divisor splitting. Its initial data $A_x^\circ(1)$ change at nonintegral cutoffs. The identity with the original initial data would determine the original array.

Fix $0<\varepsilon<1$. There are two examples, both satisfying $|g(x)|\le\varepsilon e^{-x}$ and the unaltered limiting mean (2). For **every sufficiently large integer** $Q$ both examples satisfy
$$
 \min_{0\le a\le Q/(10\log^{3/2} Q)}\widetilde E_Q(a)
          \ \ge\ Q^{1-o(1)} . \tag{13}
$$
In the first example $g$ is supported on countably many rational points and the array agrees with the original at all prime powers for every integer cutoff. In the second $g$ is smooth and the modified array agrees with the original at all prime powers in the entire initial segment of length $Q^{1-o(1)}$ that witnesses (13). Neither example satisfies the exact von Mangoldt identity at all composites.

### Construction with a moving interval

For $A\ge A_0$ with $A_0$ a sufficiently large absolute integer, put
$$
 C(A)=(\log A)^{1/4},\qquad h(A)=1/\log A,\qquad
 \lambda(A)=\varepsilon\exp(-C(A)-1).
$$
For each rational $x=A/b$ in lowest terms with $A\ge A_0$, prescribe
$$
 g(A/b)=\lambda(A)\mu(b)
 \quad\text{if } b \text{ is squarefree composite and }
 C(A)\le A/b\le C(A)+h(A).
$$
Set $g=0$ elsewhere. The support is locally finite since bounded $x$ bounds $A$ and then $b$. Each argument $Q/p^j$ or $Q$ has reduced denominator a prime power or one, so the modified arrays agree at every prime power for all integer cutoffs.

Write $C=C(Q)$, $h=h(Q)$, $X=Q/C$, $R=Qh/C^2=Q/L^{3/2}$. The crucial separation is
$$
 C(A)+h(A)<C-h\qquad (A_0\le A\le Q/2)
$$
for large $Q$. Indeed $C(A)+h(A)$ is increasing in this range, and $C(Q)-C(Q/2)\gg L^{-3/4}$ whereas $h(Q/2)+h(Q)=O(L^{-1})$. Thus at an argument $Q/d\ge C-h$, a nonzero perturbation is possible only when $(d,Q)=1$. Otherwise the reduced numerator is at most $Q/2$.

Consequently, throughout $1\le n\le Q/(C-h)$, the only modified divisors are precisely the squarefree composites $d$ coprime to $Q$ in the interval
$$
 I=[Q/(C+h),Q/C].
$$
Every such divisor contributes only at $n=d$, since $2Q/(C+h)>Q/(C-h)$. There the change in $LB_Q(n)$ is the positive number $\lambda(Q)$.

The number $M_Q$ of such divisors satisfies $M_Q\gg R/\log L$. In detail, by summing $\sum_{r^2\mid n}\mu(r)$ and imposing coprimality by inclusion-exclusion, the number of squarefree integers in $I$ coprime to $Q$ is
$$
 |I|\frac{\varphi(Q)}Q\prod_{p\nmid Q}(1-p^{-2})
 +O\big(\sqrt Q\,(1+2^{\nu(Q)})\big).
$$
Here $|I|\asymp R$ denotes length. The error includes completing the sum of $\mu(r)/r^2$ beyond $\sqrt Q$. One has $2^{\nu(Q)}\ll Q^{1/4}$ by separating the finitely many primes below $16$. Also $Q/\varphi(Q)\ll\log L$ by applying the product bound of §5 through $L$ and bounding the logarithm of the remaining product by $O(\nu(Q)/L)=O(1)$. The number of primes in $I$ is $O(R/L+X e^{-c\sqrt L})$, which is negligible.

For the last assertion and below we use the classical remainder $\psi(x)=x+O(x e^{-c\sqrt{\log x}})$. This follows also from the Möbius estimate cited for (7). Write $\Lambda=\mu*\log$ and split the convolution at $d\le\sqrt x$ in the Möbius variable. For those $d$, sum the logarithms up to $x/d$ by the integral estimate, giving $x\sum_{d\le\sqrt x}\mu(d)(\log(x/d)-1)/d+O(\sqrt x\log x)$. Complete both series as in (7). For $d>\sqrt x$, sum the Möbius interval first against each $\log m$ with $m\le\sqrt x$ and use the same estimate, absorbing logarithms by decreasing $c$. Applying this result at the two endpoints of $I$ bounds the primes there, since each prime in $I$ contributes $\gg L$.

For $0\le a\le R/10$ consider all integers
$$
 Q/(3C)\le j\le Q/(3(C-h/2)).
$$
There are $\asymp R$ of them. For large $Q$ all are at most $J$, and
$$
 a+2j<Q/(C+h)\le Q/C\le a+3j\le Q/(C-h).
$$
For the last inequality use $Q/(C-h)-Q/(C-h/2)\ge R/2$. Thus the whole change in $LT_j(a)$ is $+\lambda(Q)M_Q$. The original value has modulus $O(X e^{-c\sqrt L})=o(\lambda(Q)M_Q)$ by (1) and the prime number theorem with remainder. The indicated indices alone yield
$$
 \widetilde E_Q(a)\gg
 \frac{R\,\lambda(Q)^2 M_Q^2}{X^2 L^2}=Q^{1-o(1)}
$$
uniformly on the claimed range, proving (13).

### Smooth version at all large cutoffs

Replace each prescribed nonzero point $x=A/b$ by a smooth bump of that signed height at $x$ and absolute value at most $\lambda(A)$, with support inside
$$
 (C(A)-h(A), C(A)+2h(A)).
$$
Take the supports disjoint and so small that each avoids every other positive rational in this interval with reduced numerator at most $A^{16}$. These constraints are possible by local finiteness of the centers and finiteness of the forbidden set for each center. Their sum is smooth, with $|g(x)|\le\varepsilon e^{-x}$. No uniform bound on the derivatives at infinity is asserted.

For $Q/d\ge C(Q)-h(Q)$ an intersecting bump must have $C(A)\ge C(Q)/2$ for all large $Q$, since $h(A)$ is bounded. Hence $Q\le A^{16}$. The reduced numerator of $Q/d$ is at most $Q$, so it can meet this bump only at its center. The smooth and countable versions therefore agree on the entire segment $1\le n\le Q/(C-h)$. This proves (13) for the smooth version, including the claimed prime-power agreement on that segment.

### Verification of the shift mean

By the finite Fourier calculation it suffices to show that the perturbation alone has period mean energy $o(1)$. The same short-interval comparison then holds for its whole energy, and the triangle inequality for the square root of the mean gives (2).

First restrict to levels with reduced numerator $A$ beyond any fixed bound, so $|g(x)|\le \alpha/x$ with $\alpha$ tending to zero as that index increases. For every $q$ the absolute perturbation to $c_q$ is then at most $\alpha/(qL)$ by summing over multiples. The positive inner sum in (5) is $O(q\log(2q))$ even extended to all $j$, by the calculation of (6). The resulting period mean is $O(\alpha^2)$ uniformly in $Q$.

The finitely many remaining levels in the countable-support case affect at most a fixed number of divisors for any $Q$. For a single divisor $d$ the square root of its contribution is bounded by
$$
 \frac{|g(Q/d)|}{d L}
 \left(C\sum_{q\mid d}q\log(2q)\right)^{1/2}\ll 1/L
$$
using $\sum_{q\le d,\ q\mid d}q\le d(1+\log d)$. For the finitely many smooth levels write their sum as $g_0$, a fixed smooth function of compact support in $(1,\infty)$. Repeat (7) with
$$
 R_0(x)\quad\text{replaced by}\quad
 \sum_{n\le x}\frac{\mu(n)}n g_0(x/n).
$$
This quantity is bounded and tends to zero by partial summation on a fixed range of multiples of $x$ and the prime number theorem. The same probability estimate proves that the coefficient perturbation is $o(1)/(\varphi(q)L)$ uniformly for $q\le Q^{1-\epsilon}$ at each fixed $\epsilon>0$, and $O(1)/(\varphi(q)L)$ on the remaining range. As in §2 this gives vanishing mean. Finally let $\alpha$ tend to zero. This proves both examples.

The distinction for the original problem is exactness on composites. These perturbations preserve the divisor splitting but change the weight in the sum of fractional parts. They do not give a counterexample for the exact logarithm.
